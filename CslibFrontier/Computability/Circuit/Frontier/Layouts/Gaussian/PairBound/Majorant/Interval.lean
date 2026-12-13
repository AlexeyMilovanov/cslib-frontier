/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Gaussian.PairBound.Analytic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-point interval semantics and combinator soundness

This module interprets the integer fixed-point interval arithmetic of `CertChecker.lean` at scale
`10 ^ 8` (`valI`, `MemI`) and proves soundness of every primitive interval combinator (`ivAdd`,
`ivSub`, `ivNeg`, `ivAbs`, `ivMax`, `ivScaleInt`, `ivDivInt`, `ivMul`, `ivSq`, `ivDivPos`,
`ivQeval`, `ivQslope`), midpoint/radius enclosures (`boxMid`, `ival_mid_rad`), table lookups
(`match_quad6`), and the one-dimensional quadratic maximizer (`bound1dIv_sound`).

## Main definitions

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.valI`: fixed-point interpretation
  `n ↦ (n : ℝ) / 10 ^ 8`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.MemI`: real interval membership structure
  `valI v.lo ≤ x` and `x ≤ valI v.hi`.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.boxMid`: real midpoint `valI (lo + hi) / 2`.
* `memI_auto`: scoped tactic discharging structural `MemI` enclosure goals from hypotheses in
  context.

## Main results

* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.memI_mul`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.memI_sq`,
  `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.memI_divPos`: soundness of outward-rounded
  multiplication, squaring, and positive division.
* `Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant.bound1dIv_sound`: soundness of the
  one-dimensional quadratic bound `s * δ - A * δ ^ 2 ≤ valI (Cert.bound1dIv sl curv dmaxHi)`.

## Implementation notes

`CertChecker.lean` implements integer arithmetic using case splits on `Int.ofNat` and `Int.negSucc`
for fast kernel reduction. This module bridges those kernel combinators back to standard `Int`
operations (`intAdd_eq`, `intSub_eq`, `ible_iff`, `iblt_iff`, `imax_eq`, `imin_eq`) before
transferring rounding inequalities through `valI`. The `memI_auto`
tactic is declared `scoped` inside this internal namespace so downstream clients of `Majorant.lean`
never inherit custom tactic syntax.
-/

public section

open Real

namespace Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant

/-! ### Fixed-point interpretation and interval membership -/

/-- Fixed-point interpretation of a scaled integer `n` at scale `10 ^ 8`. -/
@[expose] noncomputable def valI (n : Int) : ℝ := (n : ℝ) / 100000000

/-- Membership of a real number `x` in the closed fixed-point interval `[valI v.lo, valI v.hi]`. -/
structure MemI (x : ℝ) (v : Cert.Ival) : Prop where
  /-- Lower endpoint bound `valI v.lo ≤ x`. -/
  lo_le : valI v.lo ≤ x
  /-- Upper endpoint bound `x ≤ valI v.hi`. -/
  le_hi : x ≤ valI v.hi

/-! ### Kernel reduction and integer combinator equations -/

private theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) :
    Cert.forceNat n k = k n := by
  cases n <;> rfl

theorem bindInt_eq {α : Type} (x : Int) (k : Int → α) :
    Cert.bindInt x k = k x := rfl

theorem bindIval_eq {α : Type} (v : Cert.Ival) (k : Cert.Ival → α) :
    Cert.bindIval v k = k v := rfl

private theorem forceInt_eq {α : Type} (x : Int) (k : Int → α) :
    Cert.forceInt x k = k x := by
  cases x with
  | ofNat n | negSucc n => simp only [Cert.forceInt, forceNat_eq]

theorem evalBox_eq (b : Cert.BoxI) : Cert.evalBox b = some b := by
  cases b
  simp only [Cert.evalBox, forceInt_eq]

private theorem negNat_eq (n : Nat) : Cert.negNat n = -(n : Int) := by
  cases n <;> rfl

theorem intAdd_eq (a b : Int) : Cert.intAdd a b = a + b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc k =>
      dsimp only [Cert.intAdd, Cert.intAddPosNeg]
      cases h : Nat.ble (Nat.add k 1) m <;>
        simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Nat.add_eq, Nat.sub_eq,
          Int.ofNat_eq_natCast] at h ⊢ <;>
        omega
  | negSucc k =>
    cases b with
    | ofNat n =>
      dsimp only [Cert.intAdd, Cert.intAddNeg]
      cases h : Nat.ble (Nat.add k 1) n <;>
        simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Nat.add_eq, Nat.sub_eq,
          Int.ofNat_eq_natCast] at h ⊢ <;>
        omega
    | negSucc j =>
      dsimp only [Cert.intAdd, Cert.intAddNeg]
      simp only [Nat.add_eq]
      omega

theorem intSub_eq (a b : Int) : Cert.intSub a b = a - b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      dsimp only [Cert.intSub]
      cases h : Nat.ble n m <;>
        simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Nat.sub_eq,
          Int.ofNat_eq_natCast] at h ⊢ <;>
        omega
    | negSucc k =>
      dsimp only [Cert.intSub]
      simp only [Nat.add_eq, Int.ofNat_eq_natCast]
      omega
  | negSucc k =>
    cases b with
    | ofNat n =>
      dsimp only [Cert.intSub, Cert.intSubNeg]
      simp only [Nat.add_eq, Int.ofNat_eq_natCast]
      omega
    | negSucc j =>
      dsimp only [Cert.intSub, Cert.intSubNeg]
      cases h : Nat.ble k j <;>
        simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Nat.sub_eq,
          Int.ofNat_eq_natCast] at h ⊢ <;>
        omega

private theorem intNeg_eq (a : Int) : Cert.intNeg a = -a := by
  cases a with
  | ofNat m => exact negNat_eq m
  | negSucc k => rfl

theorem ible_iff (a b : Int) : Cert.ible a b = true ↔ a ≤ b := by
  cases a <;> cases b <;>
    simp only [Cert.ible, Nat.ble_eq, Bool.false_eq_true, true_iff, false_iff,
      Int.ofNat_eq_natCast] <;>
    omega

theorem ible_false_iff (a b : Int) : Cert.ible a b = false ↔ b < a := by
  rw [Bool.eq_false_iff, ne_eq, ible_iff]
  omega

theorem iblt_iff (a b : Int) : Cert.iblt a b = true ↔ a < b := by
  cases a <;> cases b <;>
    simp only [Cert.iblt, Nat.ble_eq, Bool.false_eq_true, true_iff, false_iff, Nat.add_eq,
      Int.ofNat_eq_natCast] <;>
    omega

theorem iblt_false_iff (a b : Int) : Cert.iblt a b = false ↔ b ≤ a := by
  rw [Bool.eq_false_iff, ne_eq, iblt_iff]
  omega

theorem imax_eq (a b : Int) : Cert.imax a b = max a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      dsimp only [Cert.imax]
      cases h : Nat.ble m n <;>
        simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Int.ofNat_eq_natCast] at h ⊢ <;>
        omega
    | negSucc k =>
      simp only [Cert.imax, Int.ofNat_eq_natCast]
      omega
  | negSucc k =>
    cases b with
    | ofNat n =>
      simp only [Cert.imax, Int.ofNat_eq_natCast]
      omega
    | negSucc j =>
      dsimp only [Cert.imax]
      cases h : Nat.ble j k <;>
        simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq] at h ⊢ <;>
        omega

theorem imin_eq (a b : Int) : Cert.imin a b = min a b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      dsimp only [Cert.imin]
      cases h : Nat.ble m n <;>
        simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Int.ofNat_eq_natCast] at h ⊢ <;>
        omega
    | negSucc k =>
      simp only [Cert.imin, Int.ofNat_eq_natCast]
      omega
  | negSucc k =>
    cases b with
    | ofNat n =>
      simp only [Cert.imin, Int.ofNat_eq_natCast]
      omega
    | negSucc j =>
      dsimp only [Cert.imin]
      cases h : Nat.ble j k <;>
        simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq] at h ⊢ <;>
        omega

private theorem intEq_iff (a b : Int) : Cert.intEq a b = true ↔ a = b := by
  cases a <;> cases b <;>
    simp [Cert.intEq]

theorem boxEq_iff (a b : Cert.BoxI) : Cert.boxEq a b = true ↔ a = b := by
  cases a
  cases b
  simp only [Cert.boxEq, Bool.and_eq_true, intEq_iff, Cert.BoxI.mk.injEq]
  tauto

/-! ### Order and algebraic properties of `valI` -/

private theorem valI_strictMono : StrictMono valI :=
  fun _ _ h => div_lt_div_of_pos_right (by exact_mod_cast h) (by norm_num)

theorem valI_mono {a b : Int} (h : a ≤ b) : valI a ≤ valI b :=
  valI_strictMono.monotone h

theorem valI_lt {a b : Int} (h : a < b) : valI a < valI b :=
  valI_strictMono h

theorem MemI.lo_le_hi {x : ℝ} {v : Cert.Ival} (h : MemI x v) : v.lo ≤ v.hi :=
  valI_strictMono.le_iff_le.mp (h.lo_le.trans h.le_hi)

theorem valI_zero : valI 0 = 0 := by
  unfold valI
  simp only [Int.cast_zero, zero_div]

theorem valI_pos {b : Int} (h : 0 < b) : 0 < valI b :=
  valI_zero ▸ valI_lt h

theorem valI_nonneg {b : Int} (h : 0 ≤ b) : 0 ≤ valI b :=
  valI_zero ▸ valI_mono h

theorem valI_neg {a : Int} (h : a < 0) : valI a < 0 :=
  valI_zero ▸ valI_lt h

theorem valI_neg_int (a : Int) : valI (-a) = -valI a := by
  simp only [valI, Int.cast_neg, neg_div]

private theorem valI_neg_eq (a : Int) : valI (Int.neg a) = -valI a :=
  valI_neg_int a

theorem valI_add (a b : Int) : valI (a + b) = valI a + valI b := by
  unfold valI
  push_cast
  ring

theorem valI_sub (a b : Int) : valI (a - b) = valI a - valI b := by
  unfold valI
  push_cast
  ring

theorem valI_int_mul (k a : Int) : valI (k * a) = k * valI a := by
  unfold valI
  push_cast
  ring

theorem valI_max (a b : Int) : valI (max a b) = max (valI a) (valI b) :=
  valI_strictMono.monotone.map_max

theorem valI_min (a b : Int) : valI (min a b) = min (valI a) (valI b) :=
  valI_strictMono.monotone.map_min

theorem valI_imax (a b : Int) : valI (Cert.imax a b) = max (valI a) (valI b) := by
  rw [imax_eq, valI_max]

theorem valI_ite (cond : Bool) (x : Int) :
    valI (if cond then x else 0) = if cond then valI x else 0 := by
  cases cond
  · exact valI_zero
  · rfl

theorem valI_certScale : valI Cert.certScale = 1 := by
  unfold valI Cert.certScale
  norm_num

theorem valI_cminI : valI Cert.cminI = 79998000 / 100000000 := by
  unfold valI Cert.cminI
  norm_num

theorem valI_sminI : valI Cert.sminI = 94280000 / 100000000 := by
  unfold valI Cert.sminI
  norm_num

theorem valI_maxoI : valI Cert.maxoI = 10001000 / 100000000 := by
  unfold valI Cert.maxoI
  norm_num

theorem valI_c2I : valI Cert.c2I = 1322905 / 1000000 := by
  unfold valI Cert.c2I
  norm_num

theorem valI_targetI : valI Cert.targetI = 27735 / 100000 := by
  unfold valI Cert.targetI
  norm_num

theorem imin4_le (a b c d : Int) :
    Cert.imin (Cert.imin a b) (Cert.imin c d) ≤ a ∧
    Cert.imin (Cert.imin a b) (Cert.imin c d) ≤ b ∧
    Cert.imin (Cert.imin a b) (Cert.imin c d) ≤ c ∧
    Cert.imin (Cert.imin a b) (Cert.imin c d) ≤ d := by
  simp only [imin_eq]
  exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩

/-! ### Outward integer rounding bounds -/

private theorem ediv_real_le (a b : Int) (hb : 0 < b) :
    (Int.ediv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb_r]
  have hle : Int.ediv a b * b ≤ a := by
    have h1 := Int.mul_ediv_add_emod a b
    have h2 := Int.emod_nonneg a (by omega : b ≠ 0)
    change b * Int.ediv a b + a % b = a at h1
    linarith [mul_comm b (Int.ediv a b)]
  exact_mod_cast hle

private theorem fdivNeg_eq (m d : Nat) (hd : 0 < d) :
    Cert.fdivNeg m d = Int.ediv (-(m : Int)) (d : Int) := by
  cases d with
  | zero => omega
  | succ d' =>
    cases m with
    | zero =>
      change (0 : Int) = (0 : Int) / ((d' + 1 : Nat) : Int)
      simp only [Int.zero_ediv]
    | succ k => rfl

private theorem cdivNat_eq (m d : Nat) (hd : 0 < d) :
    (Cert.cdivNat m d : Int) = -Int.ediv (-(m : Int)) (d : Int) := by
  unfold Cert.cdivNat
  cases d with
  | zero => omega
  | succ d' =>
    cases m with
    | zero =>
      have hz : Nat.div (Nat.add 0 (Nat.sub (d' + 1) 1)) (d' + 1) = 0 := by
        change (0 + (d' + 1 - 1)) / (d' + 1) = 0
        exact Nat.div_eq_of_lt (by omega)
      rw [hz]
      change (0 : Int) = -((0 : Int) / ((d' + 1 : Nat) : Int))
      simp only [Int.zero_ediv, neg_zero]
    | succ k =>
      have hdiv : Int.ediv (-((k + 1 : Nat) : Int)) ((d' + 1 : Nat) : Int) =
          Int.negSucc (k / (d' + 1)) := rfl
      rw [hdiv]
      have hnat : Nat.div (Nat.add (k + 1) (Nat.sub (d' + 1) 1)) (d' + 1) = k / (d' + 1) + 1 := by
        change (k + 1 + (d' + 1 - 1)) / (d' + 1) = k / (d' + 1) + 1
        have h1 : k + 1 + (d' + 1 - 1) = k + (d' + 1) := by omega
        rw [h1, Nat.add_div_right k (by omega)]
      rw [hnat, Int.negSucc_eq]
      omega

private theorem cdivNeg_eq (m d : Nat) :
    Cert.cdivNeg m d = -Int.ediv (m : Int) (d : Int) := by
  rw [Cert.cdivNeg, negNat_eq]
  rfl

private theorem cdiv_eq_neg_ediv (a b : Int) (hb : 0 < b) :
    Cert.cdiv a b = -Int.ediv (-a) b := by
  cases b with
  | ofNat d =>
    have hd : 0 < d := by
      simp only [Int.ofNat_eq_natCast] at hb
      omega
    cases a with
    | ofNat m => exact cdivNat_eq m d hd
    | negSucc k =>
      dsimp only [Cert.cdiv]
      rw [cdivNeg_eq]
      congr 2
  | negSucc _ =>
    simp only [Int.negSucc_eq] at hb
    omega

private theorem le_cdiv_real (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (Cert.cdiv a b : ℝ) := by
  rw [cdiv_eq_neg_ediv a b hb]
  simpa only [Int.cast_neg, neg_div, neg_neg] using neg_le_neg (ediv_real_le (-a) b hb)

-- Transfer the integer rounding inequalities to the fixed-point interpretation.
private theorem valI_ediv_le (a b : Int) (hb : 0 < b) :
    valI (a / b) ≤ valI a / (b : ℝ) := by
  unfold valI
  rw [div_right_comm (a : ℝ)]
  exact div_le_div_of_nonneg_right (ediv_real_le a b hb) (by norm_num)

theorem valI_le_cdiv (a b : Int) (hb : 0 < b) :
    valI a / (b : ℝ) ≤ valI (Cert.cdiv a b) := by
  unfold valI
  rw [div_right_comm (a : ℝ)]
  exact div_le_div_of_nonneg_right (le_cdiv_real a b hb) (by norm_num)

private theorem valI_mul_scale (a b : Int) :
    valI (Int.mul a b) / (Cert.certScale : ℝ) = valI a * valI b := by
  unfold valI Cert.certScale
  change ((a * b : Int) : ℝ) / 100000000 / 100000000 = _
  push_cast
  ring

private theorem valI_div_scale (a b : Int) (hb : 0 < b) :
    valI (Int.mul a Cert.certScale) / (b : ℝ) = valI a / valI b := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold valI Cert.certScale
  change ((a * 100000000 : Int) : ℝ) / 100000000 / (b : ℝ) = _
  push_cast
  field_simp

/-! ### Soundness of basic interval operations -/

theorem memI_const (n : Int) : MemI (valI n) (Cert.ivConst n) :=
  ⟨le_rfl, le_rfl⟩

theorem memI_pi : MemI π Cert.ivPi := by
  refine ⟨?_, ?_⟩
  · unfold valI Cert.ivPi Cert.piLoI
    linarith [pi_gt_d20]
  · unfold valI Cert.ivPi Cert.piHiI
    linarith [pi_lt_d20]

theorem memI_add {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) :
    MemI (x + y) (Cert.ivAdd a b) := by
  rcases ha with ⟨ha0, ha1⟩
  rcases hb with ⟨hb0, hb1⟩
  refine ⟨?_, ?_⟩ <;>
    simp only [Cert.ivAdd, intAdd_eq, valI] at ha0 ha1 hb0 hb1 ⊢ <;>
    cast_linarith

theorem memI_sub {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) :
    MemI (x - y) (Cert.ivSub a b) := by
  rcases ha with ⟨ha0, ha1⟩
  rcases hb with ⟨hb0, hb1⟩
  refine ⟨?_, ?_⟩ <;>
    simp only [Cert.ivSub, intSub_eq, valI] at ha0 ha1 hb0 hb1 ⊢ <;>
    cast_linarith

theorem memI_neg {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (-x) (Cert.ivNeg a) := by
  rcases ha with ⟨ha0, ha1⟩
  refine ⟨?_, ?_⟩ <;>
    simp only [Cert.ivNeg, intNeg_eq, valI] at ha0 ha1 ⊢ <;>
    cast_linarith

theorem memI_max {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) :
    MemI (max x y) (Cert.ivMax a b) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [Cert.ivMax, imax_eq, valI_strictMono.monotone.map_max]
  · exact max_le_max ha.lo_le hb.lo_le
  · exact max_le_max ha.le_hi hb.le_hi

private theorem abs_le_valI_max {x : ℝ} {lo hi : Int} (h : MemI x ⟨lo, hi⟩) :
    |x| ≤ valI (max (Int.neg lo) hi) := by
  rw [valI_strictMono.monotone.map_max, valI_neg_eq, abs_le]
  have hneg := neg_le_neg (le_max_left (-valI lo) (valI hi))
  rw [neg_neg] at hneg
  exact ⟨hneg.trans h.lo_le, h.le_hi.trans (le_max_right _ _)⟩

private theorem abs_le_valI_ble_max {x : ℝ} {a0m a1 : Nat}
    (ha : MemI x ⟨.negSucc a0m, .ofNat a1⟩) :
    |x| ≤ valI (.ofNat (Bool.casesOn (Nat.ble (Nat.add a0m 1) a1) (Nat.add a0m 1) a1)) := by
  have hm := abs_le_valI_max ha
  cases h : Nat.ble (Nat.add a0m 1) a1
  · simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Nat.not_le, Nat.add_eq] at h
    exact hm.trans (valI_mono (max_le le_rfl (Int.ofNat_le.mpr h.le)))
  · simp only [Nat.ble_eq, Nat.add_eq] at h
    exact hm.trans (valI_mono (max_le (Int.ofNat_le.mpr h) le_rfl))

theorem memI_abs {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI |x| (Cert.ivAbs a) := by
  obtain ⟨lo, hi⟩ := a
  cases lo with
  | ofNat a0 =>
    have hnn : 0 ≤ valI (.ofNat a0) := valI_nonneg (Int.natCast_nonneg a0)
    simpa only [Cert.ivAbs, abs_of_nonneg (hnn.trans ha.lo_le)] using ha
  | negSucc a0m =>
    cases hi with
    | ofNat a1 => exact ⟨valI_zero ▸ abs_nonneg x, abs_le_valI_ble_max ha⟩
    | negSucc a1m =>
      have hhi' : valI (.negSucc a1m) ≤ 0 :=
        valI_zero ▸ valI_mono (Int.le_of_lt (Int.negSucc_lt_zero a1m))
      rw [abs_of_nonpos (ha.le_hi.trans hhi')]
      simpa only [Cert.ivAbs, Cert.ivAbsNeg, Cert.ivNeg, Cert.intNeg] using memI_neg ha

private theorem scaleInt_pos_eq (m : Nat) (z : Int) :
    Int.casesOn z (fun z0 => Int.ofNat (Nat.mul m z0))
      (fun z0m => Cert.negNat (Nat.mul m (Nat.add z0m 1))) = (m : Int) * z := by
  cases z with
  | ofNat z0 => rfl
  | negSucc z0m =>
    dsimp only
    rw [negNat_eq]
    simp only [Nat.mul_eq, Nat.add_eq, Int.negSucc_eq]
    push_cast
    ring

private theorem scaleInt_neg_eq (m : Nat) (z : Int) :
    Int.casesOn z (fun z0 => Cert.negNat (Nat.mul m z0))
      (fun z0m => Int.ofNat (Nat.mul m (Nat.add z0m 1))) = -(m : Int) * z := by
  cases z with
  | ofNat z0 =>
    dsimp only
    rw [negNat_eq]
    simp only [Nat.mul_eq, Int.ofNat_eq_natCast]
    push_cast
    ring
  | negSucc z0m =>
    dsimp only
    simp only [Nat.mul_eq, Nat.add_eq, Int.ofNat_eq_natCast, Int.negSucc_eq]
    push_cast
    ring

theorem memI_scaleInt (k : Int) {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI ((k : ℝ) * x) (Cert.ivScaleInt k a) := by
  cases a with | mk alo ahi =>
  rcases ha with ⟨ha0, ha1⟩
  cases k with
  | ofNat m =>
    have hkr : (0 : ℝ) ≤ (m : ℝ) := by positivity
    refine ⟨?_, ?_⟩ <;>
      simp only [Cert.ivScaleInt, scaleInt_pos_eq, valI] at ha0 ha1 ⊢ <;>
      push_cast <;>
      rw [mul_div_assoc]
    · exact mul_le_mul_of_nonneg_left ha0 hkr
    · exact mul_le_mul_of_nonneg_left ha1 hkr
  | negSucc km =>
    have hk_eq : (Int.negSucc km : Int) = -((Nat.add km 1 : Nat) : Int) := by
      simp only [Nat.add_eq, Int.negSucc_eq]
      omega
    have hkr : ((Int.negSucc km : Int) : ℝ) ≤ 0 := by
      exact_mod_cast (Int.le_of_lt (Int.negSucc_lt_zero km))
    refine ⟨?_, ?_⟩ <;>
      simp only [Cert.ivScaleInt, Cert.ivScaleIntNeg, scaleInt_neg_eq, valI] at ha0 ha1 ⊢ <;>
      rw [← hk_eq] <;>
      push_cast at hkr ⊢ <;>
      rw [mul_div_assoc]
    · exact mul_le_mul_of_nonpos_left ha1 hkr
    · exact mul_le_mul_of_nonpos_left ha0 hkr

theorem memI_divInt {k : Int} (hk : 0 < k) {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (x / (k : ℝ)) (Cert.ivDivInt a k) := by
  have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.le
  cases k with
  | negSucc _ =>
    simp only [Int.negSucc_eq] at hk
    omega
  | ofNat d =>
    cases d with
    | zero =>
      simp only [Int.ofNat_eq_natCast] at hk
      omega
    | succ d' =>
      cases a with | mk lo hi =>
      have hlo : (Cert.ivDivInt ⟨lo, hi⟩ (.ofNat (d' + 1))).lo = lo / ((d' + 1 : Nat) : Int) := by
        cases lo <;> rfl
      have hhi : (Cert.ivDivInt ⟨lo, hi⟩ (.ofNat (d' + 1))).hi =
          Cert.cdiv hi ((d' + 1 : Nat) : Int) := by
        cases hi <;> rfl
      have hkd : (0 : Int) < ((d' + 1 : Nat) : Int) := by omega
      exact ⟨hlo ▸ (valI_ediv_le lo ((d' + 1 : Nat) : Int) hkd).trans
          (div_le_div_of_nonneg_right ha.lo_le hk'),
        hhi ▸ (div_le_div_of_nonneg_right ha.le_hi hk').trans
          (valI_le_cdiv hi ((d' + 1 : Nat) : Int) hkd)⟩

theorem memI_ofNat_mul (n : ℕ) [n.AtLeastTwo] {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (OfNat.ofNat n * x) (Cert.ivScaleInt (OfNat.ofNat n) a) := by
  simpa only [Int.cast_ofNat] using memI_scaleInt (OfNat.ofNat n) ha

theorem memI_div_ofNat (n : ℕ) [n.AtLeastTwo] {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (x / OfNat.ofNat n) (Cert.ivDivInt a (OfNat.ofNat n)) := by
  have hn : (0 : Int) < OfNat.ofNat n := by
    have := Nat.AtLeastTwo.prop (n := n)
    change (0 : Int) < (n : Int)
    omega
  simpa only [Int.cast_ofNat] using memI_divInt hn ha

theorem memI_zero : MemI 0 (Cert.ivConst 0) := by
  simpa only [valI_zero] using memI_const 0

theorem memI_one : MemI 1 (Cert.ivConst Cert.certScale) := by
  simpa only [valI_certScale] using memI_const Cert.certScale

theorem memI_ofNat_const (n : ℕ) [n.AtLeastTwo] :
    MemI (OfNat.ofNat n) (Cert.ivConst (OfNat.ofNat n * Cert.certScale)) := by
  have h : valI (OfNat.ofNat n * Cert.certScale) = OfNat.ofNat n := by
    rw [valI_int_mul, valI_certScale, mul_one]
    norm_cast
  simpa only [h] using memI_const (OfNat.ofNat n * Cert.certScale)

theorem pi_lo_pos : 0 < Cert.ivPi.lo := by decide

theorem two_pi_lo_pos : 0 < Cert.ivTwoPi.lo := by decide

theorem three_pi_lo_pos : 0 < (Cert.ivScaleInt 3 Cert.ivPi).lo := by decide

theorem four_pi_lo_pos : 0 < Cert.ivFourPi.lo := by decide

private theorem ival_eq_of_lo_hi {a b : Cert.Ival} (hlo : a.lo = b.lo) (hhi : a.hi = b.hi) :
    a = b := by
  cases a
  cases b
  congr

theorem memI_twoPi : MemI (2 * π) Cert.ivTwoPi := by
  have heq : Cert.ivTwoPi = Cert.ivScaleInt 2 Cert.ivPi :=
    ival_eq_of_lo_hi (by decide +kernel) (by decide +kernel)
  rw [heq]
  exact memI_ofNat_mul 2 memI_pi

theorem memI_fourPi : MemI (4 * π) Cert.ivFourPi := by
  have heq : Cert.ivFourPi = Cert.ivScaleInt 4 Cert.ivPi :=
    ival_eq_of_lo_hi (by decide +kernel) (by decide +kernel)
  rw [heq]
  exact memI_ofNat_mul 4 memI_pi

theorem memI_imax_zero_of_nonneg {x : ℝ} {v : Cert.Ival} (hx : 0 ≤ x) (hm : MemI x v) :
    MemI x ⟨Cert.imax 0 v.lo, v.hi⟩ := by
  refine ⟨?_, hm.le_hi⟩
  simp only [imax_eq, valI_strictMono.monotone.map_max, valI_zero]
  exact max_le hx hm.lo_le

theorem memI_ivMax_zero_of_nonneg {x : ℝ} {v : Cert.Ival} (hx : 0 ≤ x) (hm : MemI x v) :
    MemI x (Cert.ivMax (Cert.ivConst 0) v) := by
  have h := memI_max memI_zero hm
  rwa [max_eq_right hx] at h

/-! ### Outward-rounded multiplication, squaring, and positive division -/

private theorem mul_mem_corners {x0 x1 y0 y1 x y : ℝ}
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1) :
    min (min (x0 * y0) (x0 * y1)) (min (x1 * y0) (x1 * y1)) ≤ x * y ∧
    x * y ≤ max (max (x0 * y0) (x0 * y1)) (max (x1 * y0) (x1 * y1)) := by
  have step1 : min (x0 * y) (x1 * y) ≤ x * y ∧ x * y ≤ max (x0 * y) (x1 * y) := by
    rcases le_or_gt 0 y with hy | hy
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx0 hy),
        (mul_le_mul_of_nonneg_right hx1 hy).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx1 hy.le),
        (mul_le_mul_of_nonpos_right hx0 hy.le).trans (le_max_left _ _)⟩
  have step_y (c : ℝ) : min (c * y0) (c * y1) ≤ c * y ∧ c * y ≤ max (c * y0) (c * y1) := by
    rcases le_or_gt 0 c with hc | hc
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy0 hc),
        (mul_le_mul_of_nonneg_left hy1 hc).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy1 hc.le),
        (mul_le_mul_of_nonpos_left hy0 hc.le).trans (le_max_left _ _)⟩
  exact ⟨(min_le_min (step_y x0).1 (step_y x1).1).trans step1.1,
    step1.2.trans (max_le_max (step_y x0).2 (step_y x1).2)⟩

private theorem certScale_pos : 0 < Cert.certScale := by decide

private theorem nat_div_scale_eq (m : Nat) :
    Int.ofNat (Nat.div m 100000000) = (m : Int) / Cert.certScale := rfl

private theorem nat_cdiv_scale_eq (m : Nat) :
    Int.ofNat (Nat.div (Nat.add 99999999 m) 100000000) = Cert.cdiv (m : Int) Cert.certScale := by
  rw [Nat.add_eq, Nat.add_comm]
  rfl

private theorem fdivNeg_scale_eq (m : Nat) :
    Cert.fdivNeg m 100000000 = (-(m : Int)) / Cert.certScale :=
  fdivNeg_eq m 100000000 (by decide)

private theorem cdivNeg_scale_eq (m : Nat) :
    Cert.cdivNeg m 100000000 = Cert.cdiv (-(m : Int)) Cert.certScale := by
  rw [cdivNeg_eq, cdiv_eq_neg_ediv _ _ certScale_pos, neg_neg]
  rfl

private theorem valI_nat_div_scale_le (u v : Nat) :
    valI (.ofNat (Nat.div (Nat.mul u v) 100000000)) ≤ valI (.ofNat u) * valI (.ofNat v) := by
  rw [nat_div_scale_eq]
  exact (valI_ediv_le _ _ certScale_pos).trans_eq (valI_mul_scale (.ofNat u) (.ofNat v))

private theorem valI_fdivNeg_scale_le (u v : Nat) :
    valI (Cert.fdivNeg (Nat.mul u v) 100000000) ≤ -(valI (.ofNat u) * valI (.ofNat v)) := by
  rw [fdivNeg_scale_eq]
  refine (valI_ediv_le _ _ certScale_pos).trans_eq ?_
  have h : -((Nat.mul u v : Nat) : Int) = Int.mul (-(u : Int)) (v : Int) := by
    simp only [Nat.mul_eq, Int.mul_def]
    push_cast
    ring
  rw [h, valI_mul_scale, valI_neg_int, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
  ring

private theorem valI_le_nat_cdiv_scale (u v : Nat) :
    valI (.ofNat u) * valI (.ofNat v) ≤
      valI (.ofNat (Nat.div (Nat.add 99999999 (Nat.mul u v)) 100000000)) := by
  rw [nat_cdiv_scale_eq]
  exact (valI_mul_scale (.ofNat u) (.ofNat v)).symm.trans_le (valI_le_cdiv _ _ certScale_pos)

private theorem valI_le_cdivNeg_scale (u v : Nat) :
    -(valI (.ofNat u) * valI (.ofNat v)) ≤ valI (Cert.cdivNeg (Nat.mul u v) 100000000) := by
  rw [cdivNeg_scale_eq]
  have h : -((Nat.mul u v : Nat) : Int) = Int.mul (-(u : Int)) (v : Int) := by
    simp only [Nat.mul_eq, Int.mul_def]
    push_cast
    ring
  rw [h]
  have heq : -(valI (.ofNat u) * valI (.ofNat v)) =
      valI (Int.mul (-(u : Int)) (v : Int)) / (Cert.certScale : ℝ) := by
    rw [valI_mul_scale, valI_neg_int, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    ring
  exact heq.trans_le (valI_le_cdiv _ _ certScale_pos)

private theorem valI_negSucc_eq (k : Nat) : valI (.negSucc k) = -valI (.ofNat (Nat.add k 1)) := by
  rw [← valI_neg_int]
  congr 1

private theorem valI_ble_max_mul_le (u1 v1 u2 v2 : Nat) :
    max (valI (.ofNat u1) * valI (.ofNat v1)) (valI (.ofNat u2) * valI (.ofNat v2)) ≤
      valI (.ofNat (Nat.div (Nat.add 99999999
        (Bool.casesOn (Nat.ble (Nat.mul u1 v1) (Nat.mul u2 v2)) (Nat.mul u1 v1) (Nat.mul u2 v2)))
        100000000)) := by
  cases h : Nat.ble (Nat.mul u1 v1) (Nat.mul u2 v2) <;>
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Nat.not_le, Nat.mul_eq] at h
  · refine (max_le le_rfl ?_).trans (valI_le_nat_cdiv_scale u1 v1)
    unfold valI
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    cast_nlinarith [h.le]
  · refine (max_le ?_ le_rfl).trans (valI_le_nat_cdiv_scale u2 v2)
    unfold valI
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    cast_nlinarith [h]

private theorem valI_fdivNeg_ble_max_le (u1 v1 u2 v2 : Nat) :
    valI (Cert.fdivNeg
        (Bool.casesOn (Nat.ble (Nat.mul u1 v1) (Nat.mul u2 v2)) (Nat.mul u1 v1) (Nat.mul u2 v2))
        100000000) ≤
      min (-(valI (.ofNat u1) * valI (.ofNat v1))) (-(valI (.ofNat u2) * valI (.ofNat v2))) := by
  cases h : Nat.ble (Nat.mul u1 v1) (Nat.mul u2 v2) <;>
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Nat.not_le, Nat.mul_eq] at h
  · refine (valI_fdivNeg_scale_le u1 v1).trans (le_min le_rfl ?_)
    unfold valI
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    cast_nlinarith [h.le]
  · refine (valI_fdivNeg_scale_le u2 v2).trans (le_min ?_ le_rfl)
    unfold valI
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    cast_nlinarith [h]

private theorem mul_prod_nonneg {x y u0 u1 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hv0 : 0 ≤ v0) (hx0 : u0 ≤ x) (hx1 : x ≤ u1) (hy0 : v0 ≤ y) (hy1 : y ≤ v1) :
    u0 * v0 ≤ x * y ∧ x * y ≤ u1 * v1 :=
  ⟨mul_le_mul hx0 hy0 hv0 (hu0.trans hx0),
    mul_le_mul hx1 hy1 (hv0.trans hy0) (hu0.trans (hx0.trans hx1))⟩

private theorem mul_prod_nonneg_neg {x y u0 u1 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hv1 : 0 ≤ v1) (hx0 : u0 ≤ x) (hx1 : x ≤ u1)
    (hy0 : -v0 ≤ y) (hy1 : y ≤ -v1) :
    -(u1 * v0) ≤ x * y ∧ x * y ≤ -(u0 * v1) := by
  have h := mul_prod_nonneg hu0 hv1 hx0 hx1 (le_neg.mp hy1) (neg_le.mp hy0)
  rw [mul_neg] at h
  exact ⟨neg_le.mp h.2, le_neg.mp h.1⟩

private theorem mul_prod_neg_neg {x y u0 u1 v0 v1 : ℝ}
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (hx0 : -u0 ≤ x) (hx1 : x ≤ -u1)
    (hy0 : -v0 ≤ y) (hy1 : y ≤ -v1) :
    u1 * v1 ≤ x * y ∧ x * y ≤ u0 * v0 := by
  have h := mul_prod_nonneg hu1 hv1 (le_neg.mp hx1) (neg_le.mp hx0) (le_neg.mp hy1) (neg_le.mp hy0)
  rwa [neg_mul_neg] at h

private theorem mul_prod_mix {x y u0 u1 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hv0 : 0 ≤ v0) (hv1 : 0 ≤ v1)
    (hx0 : u0 ≤ x) (hx1 : x ≤ u1) (hy0 : -v0 ≤ y) (hy1 : y ≤ v1) :
    -(u1 * v0) ≤ x * y ∧ x * y ≤ u1 * v1 := by
  have hx : 0 ≤ x := hu0.trans hx0
  have hu1 : 0 ≤ u1 := hx.trans hx1
  exact ⟨by nlinarith, by nlinarith⟩

private theorem mul_prod_mix_neg {x y u0 u1 v0 v1 : ℝ}
    (hu0 : 0 ≤ u0) (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1)
    (hx0 : -u0 ≤ x) (hx1 : x ≤ u1) (hy0 : -v0 ≤ y) (hy1 : y ≤ -v1) :
    -(u1 * v0) ≤ x * y ∧ x * y ≤ u0 * v0 := by
  have h := mul_prod_mix hv1 hu1 hu0 (le_neg.mp hy1) (neg_le.mp hy0)
    (neg_le_neg hx1) (neg_le.mp hx0)
  rw [neg_mul_neg, mul_comm y x] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem memI_mul_straddle {x y u0 a1 v0 b1 : ℝ}
    (hu : 0 ≤ u0) (ha1 : 0 ≤ a1) (hv : 0 ≤ v0) (hb1 : 0 ≤ b1)
    (hx0 : -u0 ≤ x) (hx1 : x ≤ a1) (hy0 : -v0 ≤ y) (hy1 : y ≤ b1) :
    min (-(u0 * b1)) (-(a1 * v0)) ≤ x * y ∧ x * y ≤ max (u0 * v0) (a1 * b1) := by
  have hc := mul_mem_corners hx0 hx1 hy0 hy1
  have h1 := min_le_left (-(u0 * b1)) (-(a1 * v0))
  have h2 := min_le_right (-(u0 * b1)) (-(a1 * v0))
  have h3 := le_max_left (u0 * v0) (a1 * b1)
  have h4 := le_max_right (u0 * v0) (a1 * b1)
  exact ⟨(le_min (le_min (by nlinarith) (by linarith)) (le_min (by linarith) (by nlinarith))).trans
      hc.1,
    hc.2.trans (max_le (max_le (by linarith) (by nlinarith))
      (max_le (by nlinarith) (by linarith)))⟩

theorem memI_mul {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b) :
    MemI (x * y) (Cert.ivMul a b) := by
  obtain ⟨alo, ahi⟩ := a
  obtain ⟨blo, bhi⟩ := b
  have ha' : alo ≤ ahi := ha.lo_le_hi
  have hb' : blo ≤ bhi := hb.lo_le_hi
  have hnn : ∀ n : Nat, 0 ≤ valI (.ofNat n) := fun n => valI_nonneg (Int.natCast_nonneg n)
  have hbad {m k : Nat} (h : Int.ofNat m ≤ .negSucc k) : False :=
    not_le_of_gt (Int.negSucc_lt_zero k) ((Int.natCast_nonneg m).trans h)
  -- Dispatch on the nine feasible sign-class combinations of `[alo, ahi]` and `[blo, bhi]`.
  match alo, ahi, blo, bhi with
  | .ofNat _, .negSucc _, _, _ => exact (hbad ha').elim
  | _, _, .ofNat _, .negSucc _ => exact (hbad hb').elim
  | .ofNat a0, .ofNat _, .ofNat b0, .ofNat _ =>
    have h := mul_prod_nonneg (hnn a0) (hnn b0) ha.lo_le ha.le_hi hb.lo_le hb.le_hi
    exact ⟨(valI_nat_div_scale_le _ _).trans h.1, h.2.trans (valI_le_nat_cdiv_scale _ _)⟩
  | .ofNat a0, .ofNat _, .negSucc b0m, .ofNat b1 =>
    have h := mul_prod_mix (hnn a0) (hnn _) (hnn b1) ha.lo_le ha.le_hi
      (valI_negSucc_eq b0m ▸ hb.lo_le) hb.le_hi
    exact ⟨(valI_fdivNeg_scale_le _ _).trans h.1, h.2.trans (valI_le_nat_cdiv_scale _ _)⟩
  | .ofNat a0, .ofNat _, .negSucc b0m, .negSucc b1m =>
    have h := mul_prod_nonneg_neg (hnn a0) (hnn _) ha.lo_le ha.le_hi
      (valI_negSucc_eq b0m ▸ hb.lo_le) (valI_negSucc_eq b1m ▸ hb.le_hi)
    exact ⟨(valI_fdivNeg_scale_le _ _).trans h.1, h.2.trans (valI_le_cdivNeg_scale _ _)⟩
  | .negSucc a0m, .ofNat a1, .ofNat b0, .ofNat b1 =>
    have h := mul_prod_mix (hnn b0) (hnn _) (hnn a1) hb.lo_le hb.le_hi
      (valI_negSucc_eq a0m ▸ ha.lo_le) ha.le_hi
    refine ⟨(valI_fdivNeg_scale_le _ _).trans ?_, le_trans ?_ (valI_le_nat_cdiv_scale _ _)⟩
    · simpa only [mul_comm] using h.1
    · simpa only [mul_comm] using h.2
  | .negSucc a0m, .negSucc a1m, .ofNat b0, .ofNat b1 =>
    have h := mul_prod_nonneg_neg (hnn b0) (hnn _) hb.lo_le hb.le_hi
      (valI_negSucc_eq a0m ▸ ha.lo_le) (valI_negSucc_eq a1m ▸ ha.le_hi)
    rw [mul_comm y x, mul_comm (valI (.ofNat b1)), mul_comm (valI (.ofNat b0))] at h
    exact ⟨(valI_fdivNeg_scale_le _ _).trans h.1, h.2.trans (valI_le_cdivNeg_scale _ _)⟩
  | .negSucc a0m, .ofNat a1, .negSucc b0m, .ofNat b1 =>
    have h := memI_mul_straddle (hnn _) (hnn a1) (hnn _) (hnn b1)
      (valI_negSucc_eq a0m ▸ ha.lo_le) ha.le_hi (valI_negSucc_eq b0m ▸ hb.lo_le) hb.le_hi
    exact ⟨(valI_fdivNeg_ble_max_le _ _ _ _).trans h.1, h.2.trans (valI_ble_max_mul_le _ _ _ _)⟩
  | .negSucc a0m, .ofNat a1, .negSucc b0m, .negSucc b1m =>
    have h := mul_prod_mix_neg (hnn _) (hnn a1) (hnn _)
      (valI_negSucc_eq a0m ▸ ha.lo_le) ha.le_hi
      (valI_negSucc_eq b0m ▸ hb.lo_le) (valI_negSucc_eq b1m ▸ hb.le_hi)
    exact ⟨(valI_fdivNeg_scale_le _ _).trans h.1, h.2.trans (valI_le_nat_cdiv_scale _ _)⟩
  | .negSucc a0m, .negSucc a1m, .negSucc b0m, .ofNat b1 =>
    have h := mul_prod_mix_neg (hnn _) (hnn b1) (hnn _)
      (valI_negSucc_eq b0m ▸ hb.lo_le) hb.le_hi
      (valI_negSucc_eq a0m ▸ ha.lo_le) (valI_negSucc_eq a1m ▸ ha.le_hi)
    rw [mul_comm y x, mul_comm (valI (.ofNat b1)),
      mul_comm (valI (.ofNat (Nat.add b0m 1)))] at h
    exact ⟨(valI_fdivNeg_scale_le _ _).trans h.1, h.2.trans (valI_le_nat_cdiv_scale _ _)⟩
  | .negSucc a0m, .negSucc a1m, .negSucc b0m, .negSucc b1m =>
    have h := mul_prod_neg_neg (hnn _) (hnn _)
      (valI_negSucc_eq a0m ▸ ha.lo_le) (valI_negSucc_eq a1m ▸ ha.le_hi)
      (valI_negSucc_eq b0m ▸ hb.lo_le) (valI_negSucc_eq b1m ▸ hb.le_hi)
    exact ⟨(valI_nat_div_scale_le _ _).trans h.1, h.2.trans (valI_le_nat_cdiv_scale _ _)⟩

theorem memI_sq {x : ℝ} {a : Cert.Ival} (ha : MemI x a) :
    MemI (x ^ 2) (Cert.ivSq a) := by
  obtain ⟨lo, hi⟩ := a
  have hle : lo ≤ hi := ha.lo_le_hi
  have hnn : ∀ n : Nat, 0 ≤ valI (.ofNat n) := fun n => valI_nonneg (Int.natCast_nonneg n)
  cases lo with
  | ofNat a0 =>
    cases hi with
    | ofNat a1 =>
      exact ⟨(valI_nat_div_scale_le a0 a0).trans (by nlinarith [ha.lo_le, ha.le_hi, hnn a0]),
        le_trans (by nlinarith [ha.lo_le, ha.le_hi, hnn a0]) (valI_le_nat_cdiv_scale a1 a1)⟩
    | negSucc k =>
      exact absurd ((Int.natCast_nonneg a0).trans hle) (not_le_of_gt (Int.negSucc_lt_zero k))
  | negSucc a0m =>
    cases hi with
    | ofNat a1 =>
      dsimp only [Cert.ivSq, Cert.ivSqNeg]
      have hsq_bound (u : Nat) (h : |x| ≤ valI (.ofNat u)) :
          MemI (x ^ 2)
            ⟨.ofNat 0, .ofNat (Nat.div (Nat.add 99999999 (Nat.mul u u)) 100000000)⟩ := by
        refine ⟨valI_zero ▸ sq_nonneg x, le_trans ?_ (valI_le_nat_cdiv_scale u u)⟩
        rw [← sq, ← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg _) h _
      have habs := abs_le_valI_ble_max ha
      cases h : Nat.ble (Nat.add a0m 1) a1 <;> rw [h] at habs
      · exact hsq_bound (Nat.add a0m 1) habs
      · exact hsq_bound a1 habs
    | negSucc a1m =>
      dsimp only [Cert.ivSq, Cert.ivSqNeg]
      have ha0 := valI_negSucc_eq a0m ▸ ha.lo_le
      have ha1 := valI_negSucc_eq a1m ▸ ha.le_hi
      exact ⟨(valI_nat_div_scale_le _ _).trans (by nlinarith [ha0, ha1, hnn (Nat.add a1m 1)]),
        le_trans (by nlinarith [ha0, ha1, hnn (Nat.add a0m 1), hnn (Nat.add a1m 1)])
          (valI_le_nat_cdiv_scale _ _)⟩

theorem ivSq_lo_nonneg (a : Cert.Ival) : 0 ≤ (Cert.ivSq a).lo := by
  cases a with | mk alo ahi =>
  cases alo <;> cases ahi <;> simp only [Cert.ivSq, Cert.ivSqNeg]
  · exact Int.natCast_nonneg _
  · exact le_rfl
  · cases Nat.ble _ _ <;> exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _

private theorem divPos_lo_le {a0 : Int} {b0 b1 : Nat} (hb0 : 0 < b0) (hb1 : 0 < b1)
    {x y : ℝ} (hlo : valI a0 ≤ x) (hb : MemI y ⟨.ofNat b0, .ofNat b1⟩) :
    valI (Int.casesOn a0 (fun m => .ofNat (Nat.div (Nat.mul 100000000 m) b1))
      (fun m => Cert.fdivNeg (Nat.mul 100000000 (Nat.add m 1)) b0)) ≤ x / y := by
  have hb0_i : (0 : Int) < .ofNat b0 := Int.natCast_pos.mpr hb0
  have hb1_i : (0 : Int) < .ofNat b1 := Int.natCast_pos.mpr hb1
  have hy : 0 < y := (valI_pos hb0_i).trans_le hb.lo_le
  refine le_trans ?_ (div_le_div_of_nonneg_right hlo hy.le)
  cases a0 with
  | ofNat m =>
    dsimp only
    have heq : Int.ofNat (Nat.div (Nat.mul 100000000 m) b1) =
        Int.mul (.ofNat m) Cert.certScale / (.ofNat b1) := by
      rw [Nat.mul_eq, Nat.mul_comm]
      rfl
    rw [heq]
    exact ((valI_ediv_le _ _ hb1_i).trans_eq (valI_div_scale (.ofNat m) (.ofNat b1) hb1_i)).trans
      (div_le_div_of_nonneg_left (valI_nonneg (Int.natCast_nonneg m)) hy hb.le_hi)
  | negSucc m =>
    dsimp only
    have heq : Cert.fdivNeg (Nat.mul 100000000 (Nat.add m 1)) b0 =
        Int.mul (.negSucc m) Cert.certScale / (.ofNat b0) := by
      rw [fdivNeg_eq _ _ hb0]
      congr 1
      simp only [Nat.mul_eq, Nat.add_eq, Int.negSucc_eq, Cert.certScale, Int.mul_def]
      push_cast
      ring
    rw [heq]
    have hneg : valI (.negSucc m) ≤ 0 := (valI_neg (Int.negSucc_lt_zero m)).le
    have hmono : valI (.negSucc m) / valI (.ofNat b0) ≤ valI (.negSucc m) / y := by
      simpa only [neg_div, neg_le_neg_iff] using
        div_le_div_of_nonneg_left (neg_nonneg.mpr hneg) (valI_pos hb0_i) hb.lo_le
    exact ((valI_ediv_le _ _ hb0_i).trans_eq (valI_div_scale (.negSucc m) (.ofNat b0) hb0_i)).trans
      hmono

private theorem divPos_hi_ge {a1 : Int} {b0 b1 : Nat} (hb0 : 0 < b0) (hb1 : 0 < b1)
    {x y : ℝ} (hhi : x ≤ valI a1) (hb : MemI y ⟨.ofNat b0, .ofNat b1⟩) :
    x / y ≤ valI (Int.casesOn a1 (fun m => .ofNat (Cert.cdivNat (Nat.mul 100000000 m) b0))
      (fun m => Cert.cdivNeg (Nat.mul 100000000 (Nat.add m 1)) b1)) := by
  have hb0_i : (0 : Int) < .ofNat b0 := Int.natCast_pos.mpr hb0
  have hb1_i : (0 : Int) < .ofNat b1 := Int.natCast_pos.mpr hb1
  have hy : 0 < y := (valI_pos hb0_i).trans_le hb.lo_le
  refine (div_le_div_of_nonneg_right hhi hy.le).trans ?_
  cases a1 with
  | ofNat m =>
    dsimp only
    have heq : Int.ofNat (Cert.cdivNat (Nat.mul 100000000 m) b0) =
        Cert.cdiv (Int.mul (.ofNat m) Cert.certScale) (.ofNat b0) := by
      rw [Nat.mul_eq, Nat.mul_comm 100000000 m, Int.ofNat_eq_natCast, cdivNat_eq _ _ hb0,
        cdiv_eq_neg_ediv _ _ hb0_i]
      rfl
    rw [heq]
    exact (div_le_div_of_nonneg_left (valI_nonneg (Int.natCast_nonneg m)) (valI_pos hb0_i)
        hb.lo_le).trans
      ((valI_div_scale (.ofNat m) (.ofNat b0) hb0_i).symm.trans_le (valI_le_cdiv _ _ hb0_i))
  | negSucc m =>
    dsimp only
    have heq : Cert.cdivNeg (Nat.mul 100000000 (Nat.add m 1)) b1 =
        Cert.cdiv (Int.mul (.negSucc m) Cert.certScale) (.ofNat b1) := by
      rw [cdivNeg_eq, cdiv_eq_neg_ediv _ _ hb1_i]
      congr 2
      simp only [Nat.mul_eq, Nat.add_eq, Int.negSucc_eq, Cert.certScale, Int.mul_def]
      push_cast
      ring
    rw [heq]
    have hneg : valI (.negSucc m) ≤ 0 := (valI_neg (Int.negSucc_lt_zero m)).le
    have hmono : valI (.negSucc m) / y ≤ valI (.negSucc m) / valI (.ofNat b1) := by
      simpa only [neg_div, neg_le_neg_iff] using
        div_le_div_of_nonneg_left (neg_nonneg.mpr hneg) hy hb.le_hi
    exact hmono.trans
      ((valI_div_scale (.negSucc m) (.ofNat b1) hb1_i).symm.trans_le (valI_le_cdiv _ _ hb1_i))

theorem memI_divPos {x y : ℝ} {a b : Cert.Ival} (ha : MemI x a) (hb : MemI y b)
    (hblo : 0 < b.lo) :
    MemI (x / y) (Cert.ivDivPos a b) := by
  obtain ⟨alo, ahi⟩ := a
  obtain ⟨blo, bhi⟩ := b
  have hbhi : 0 < bhi := hblo.trans_le hb.lo_le_hi
  cases blo with
  | negSucc _ =>
    simp only [Int.negSucc_eq] at hblo
    omega
  | ofNat b0 =>
    cases bhi with
    | negSucc _ =>
      simp only [Int.negSucc_eq] at hbhi
      omega
    | ofNat b1 =>
      have hb0_n : 0 < b0 := by
        simp only [Int.ofNat_eq_natCast] at hblo
        omega
      have hb1_n : 0 < b1 := by
        simp only [Int.ofNat_eq_natCast] at hbhi
        omega
      exact ⟨divPos_lo_le hb0_n hb1_n ha.lo_le hb, divPos_hi_ge hb0_n hb1_n ha.le_hi hb⟩

private theorem divPos_one_lo_le {y : ℝ} {b : Cert.Ival} (hy : 0 < y) (hb : MemI y b) :
    valI (Cert.ivDivPos (Cert.ivConst Cert.certScale) b).lo ≤ 1 / y := by
  cases b with | mk blo bhi =>
  rcases hb with ⟨_, hb1⟩
  have hbhi_pos : 0 < bhi :=
    valI_strictMono.lt_iff_lt.mp (valI_zero.symm ▸ lt_of_lt_of_le hy hb1)
  cases blo with
  | negSucc _ =>
    dsimp only [Cert.ivDivPos]
    rw [valI_zero]
    positivity
  | ofNat b0 =>
    cases bhi with
    | negSucc _ => omega
    | ofNat b1 =>
      dsimp only [Cert.ivDivPos, Cert.ivConst, Cert.certScale]
      refine (valI_ediv_le (Int.mul Cert.certScale Cert.certScale) (.ofNat b1) hbhi_pos).trans ?_
      rw [valI_div_scale _ _ hbhi_pos, valI_certScale]
      exact one_div_le_one_div_of_le hy hb1

theorem valI_imax_zero_divPos_one_le {y : ℝ} {b : Cert.Ival} (hy : 0 < y)
    (hb : MemI y b) :
    0 ≤ valI (Cert.imax 0 (Cert.ivDivPos (Cert.ivConst Cert.certScale) b).lo) ∧
    valI (Cert.imax 0 (Cert.ivDivPos (Cert.ivConst Cert.certScale) b).lo) ≤ 1 / y := by
  rw [valI_imax, valI_zero]
  exact ⟨le_max_left _ _, max_le (div_nonneg zero_le_one hy.le) (divPos_one_lo_le hy hb)⟩

theorem four_pi_mul_const_lo_pos {k : Int} (hk : 0 < k) :
    0 < (Cert.ivMul Cert.ivFourPi (Cert.ivConst k)).lo := by
  cases k with
  | negSucc _ =>
    simp only [Int.negSucc_eq] at hk
    omega
  | ofNat m =>
    change 0 < ((1256636800 * m / 100000000 : ℕ) : Int)
    simp only [Int.ofNat_eq_natCast] at hk
    omega

/-! ### Constant intervals, quadratic polynomial intervals, and `memI_auto` -/

theorem memI_twoOverPiSq : MemI ((2 / π) ^ 2) Cert.ivTwoOverPiSq := by
  have heq : Cert.ivTwoOverPiSq =
      Cert.ivSq (Cert.ivDivPos (Cert.ivConst (2 * Cert.certScale)) Cert.ivPi) :=
    ival_eq_of_lo_hi (by decide +kernel) (by decide +kernel)
  rw [heq]
  exact memI_sq (memI_divPos (memI_ofNat_const 2) memI_pi pi_lo_pos)

theorem memI_eightOverThreePi : MemI (8 / (3 * π)) Cert.ivEightOverThreePi := by
  have heq : Cert.ivEightOverThreePi =
      Cert.ivDivPos (Cert.ivConst (8 * Cert.certScale)) (Cert.ivScaleInt 3 Cert.ivPi) :=
    ival_eq_of_lo_hi (by decide +kernel) (by decide +kernel)
  rw [heq]
  exact memI_divPos (memI_ofNat_const 8) (memI_ofNat_mul 3 memI_pi) three_pi_lo_pos

theorem memI_qeval (q : Cert.QuadI) {r : ℝ} {rv : Cert.Ival} (hr : MemI r rv) :
    MemI (quadEval q r) (Cert.ivQeval q rv) := by
  unfold quadEval Cert.ivQeval
  rw [bindIval_eq]
  change MemI (valI q.c0 - valI q.c1 * (r - valI q.r0) - valI q.c2 * (r - valI q.r0) ^ 2) _
  have hd := memI_sub hr (memI_const q.r0)
  exact memI_sub (memI_sub (memI_const q.c0) (memI_mul (memI_const q.c1) hd))
    (memI_mul (memI_const q.c2) (memI_sq hd))

theorem memI_qslope (q : Cert.QuadI) {r : ℝ} {rv : Cert.Ival} (hr : MemI r rv) :
    MemI (quadSlope q r) (Cert.ivQslope q rv) := by
  unfold quadSlope Cert.ivQslope
  rw [bindIval_eq]
  change MemI (valI q.c1 + (2 : Int) * (valI q.c2 * (r - valI q.r0))) _
  have hd := memI_sub hr (memI_const q.r0)
  exact memI_add (memI_const q.c1) (memI_scaleInt 2 (memI_mul (memI_const q.c2) hd))

theorem ivConst_lo_pos {x : Int} (h : 0 < x) : 0 < (Cert.ivConst x).lo := h

/-- Discharge positivity side goals for interval division denominators inside `memI_auto`. -/
scoped macro "memIPos" : tactic =>
  `(tactic| with_reducible first
    | exact four_pi_lo_pos
    | exact two_pi_lo_pos
    | exact pi_lo_pos
    | (apply ivConst_lo_pos
       assumption)
    | assumption)

/-- Single structural interval-enclosure step for `memI_auto`. -/
scoped macro "memIStep" : tactic =>
  `(tactic| with_reducible first
    | assumption
    | exact memI_const _
    | exact memI_pi
    | exact memI_twoPi
    | exact memI_fourPi
    | exact memI_twoOverPiSq
    | exact memI_eightOverThreePi
    | exact memI_zero
    | exact memI_one
    | refine memI_add ?_ ?_
    | refine memI_sub ?_ ?_
    | refine memI_mul ?_ ?_
    | refine memI_divPos ?_ ?_ (by memIPos)
    | refine memI_neg ?_
    | refine memI_sq ?_
    | refine memI_abs ?_
    | refine memI_max ?_ ?_
    | refine memI_qeval _ ?_
    | refine memI_div_ofNat _ ?_
    | refine memI_ofNat_mul _ ?_
    | refine memI_scaleInt _ ?_
    | exact memI_ofNat_const _)

/-- Automatically discharge `MemI` interval-enclosure goals from hypotheses in context. -/
scoped syntax "memI_auto" (" [" term,* "]")? : tactic
scoped macro_rules
  | `(tactic| memI_auto) => `(tactic| repeat memIStep)
  | `(tactic| memI_auto [$t]) =>
    `(tactic| (
        have := $t
        memI_auto))
  | `(tactic| memI_auto [$t, $ts,*]) =>
    `(tactic| (
        have := $t
        memI_auto [$ts,*]))

/-! ### Midpoints, radii, and table lookups -/

/-- Exact real midpoint of a fixed-point interval `[valI lo, valI hi]`. -/
@[expose] noncomputable def boxMid (lo hi : Int) : ℝ := valI (lo + hi) / 2

/-- Determinant `D` evaluated at the midpoint of box `b`. -/
noncomputable abbrev boxMidD (b : Cert.BoxI) : ℝ :=
  (1 + boxMid b.a0 b.a1) / 2 * ((1 + boxMid b.b0 b.b1) / 2) - (boxMid b.r0 b.r1) ^ 2

theorem boxMid_mem_and_rad {lo hi : Int} {x : ℝ} (h : MemI x ⟨lo, hi⟩) :
    MemI (boxMid lo hi) (Cert.ivDivInt (Cert.ivConst (lo + hi)) 2) ∧
    |x - boxMid lo hi| ≤ valI (Cert.cdiv (hi - lo) 2) ∧
    0 ≤ Cert.cdiv (hi - lo) 2 := by
  have hm : MemI (boxMid lo hi) (Cert.ivDivInt (Cert.ivConst (lo + hi)) 2) := by
    unfold boxMid
    memI_auto
  have habs : |x - boxMid lo hi| ≤ valI (hi - lo) / (2 : Int) := by
    rw [abs_le]
    have h1 : valI lo ≤ x := h.lo_le
    have h2 : x ≤ valI hi := h.le_hi
    unfold boxMid valI at h1 h2 ⊢
    constructor <;> cast_linarith [h1, h2]
  have hrad := habs.trans (valI_le_cdiv (hi - lo) 2 (by norm_num))
  refine ⟨hm, hrad, valI_strictMono.le_iff_le.mp ?_⟩
  rw [valI_zero]
  exact (abs_nonneg _).trans hrad

theorem ival_mid_rad {x : ℝ} {v : Cert.Ival} (h : MemI x v) :
    |x - valI ((v.lo + v.hi) / 2)| ≤ valI (Cert.cdiv (v.hi - v.lo) 2) ∧
    0 ≤ Cert.cdiv (v.hi - v.lo) 2 := by
  have hle_i : v.lo ≤ v.hi := h.lo_le_hi
  let mid := (v.lo + v.hi) / 2
  let rad := Cert.cdiv (v.hi - v.lo) 2
  have hr : rad = -((-(v.hi - v.lo)) / 2) := cdiv_eq_neg_ediv _ 2 (by decide)
  have hl :=
    (valI_mono (show mid - rad ≤ v.lo by
      dsimp only [mid]
      omega)).trans h.lo_le
  have hu :=
    h.le_hi.trans (valI_mono (show v.hi ≤ mid + rad by
      dsimp only [mid]
      omega))
  rw [valI_sub] at hl
  rw [valI_add] at hu
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by omega⟩

theorem half_one_add_boxMid_nonneg {lo hi : Int} (hlo : 0 ≤ lo) (hle : lo ≤ hi) :
    0 ≤ (1 + boxMid lo hi) / 2 := by
  unfold boxMid valI
  cast_linarith

theorem match_quad6 {β : Type*} {fail res : β} (hne : res ≠ fail)
    (ia ib ic0 ic1 ic2 ic3 : Nat)
    (f : Cert.QuadI → Cert.QuadI → Cert.QuadI → Cert.QuadI → Cert.QuadI → Cert.QuadI → β)
    (h : (match Cert.starQI ia, Cert.starQI ib, Cert.crossQI ic0,
            Cert.crossQI ic1, Cert.crossQI ic2, Cert.crossQI ic3 with
          | some qa, some qb, some qc0, some qc1, some qc2, some qc3 =>
            f qa qb qc0 qc1 qc2 qc3
          | _, _, _, _, _, _ => fail) = res) :
    ∃ qa qb qc0 qc1 qc2 qc3,
      Cert.starQI ia = some qa ∧ Cert.starQI ib = some qb ∧
      Cert.crossQI ic0 = some qc0 ∧ Cert.crossQI ic1 = some qc1 ∧
      Cert.crossQI ic2 = some qc2 ∧ Cert.crossQI ic3 = some qc3 ∧
      f qa qb qc0 qc1 qc2 qc3 = res := by
  cases hqa : Cert.starQI ia with
  | none =>
    rw [hqa] at h
    exact absurd h hne.symm
  | some qa =>
  cases hqb : Cert.starQI ib with
  | none =>
    rw [hqa, hqb] at h
    exact absurd h hne.symm
  | some qb =>
  cases hqc0 : Cert.crossQI ic0 with
  | none =>
    rw [hqa, hqb, hqc0] at h
    exact absurd h hne.symm
  | some qc0 =>
  cases hqc1 : Cert.crossQI ic1 with
  | none =>
    rw [hqa, hqb, hqc0, hqc1] at h
    exact absurd h hne.symm
  | some qc1 =>
  cases hqc2 : Cert.crossQI ic2 with
  | none =>
    rw [hqa, hqb, hqc0, hqc1, hqc2] at h
    exact absurd h hne.symm
  | some qc2 =>
  cases hqc3 : Cert.crossQI ic3 with
  | none =>
    rw [hqa, hqb, hqc0, hqc1, hqc2, hqc3] at h
    exact absurd h hne.symm
  | some qc3 =>
    rw [hqa, hqb, hqc0, hqc1, hqc2, hqc3] at h
    exact ⟨qa, qb, qc0, qc1, qc2, qc3, rfl, rfl, rfl, rfl, rfl, rfl, h⟩

/-! ### One-dimensional quadratic maximizer soundness -/

private theorem ble_min_nat (u v : Nat) :
    Int.ofNat (Bool.casesOn (Nat.ble u v) v u) = min (.ofNat u) (.ofNat v) := by
  cases h : Nat.ble u v <;>
    simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Int.ofNat_eq_natCast] at h ⊢ <;>
    omega

private theorem bound1dPt_mono_natAbs {sl1 sl2 curvLo : Int} {d : Nat}
    (h : Int.natAbs sl1 ≤ Int.natAbs sl2) :
    Cert.bound1dPt sl1 curvLo (.ofNat d) ≤ Cert.bound1dPt sl2 curvLo (.ofNat d) := by
  dsimp only [Cert.bound1dPt]
  set a1 := Int.natAbs sl1
  set a2 := Int.natAbs sl2
  have hlin : Nat.div (Nat.add 99999999 (Nat.mul a1 d)) 100000000 ≤
      Nat.div (Nat.add 99999999 (Nat.mul a2 d)) 100000000 :=
    Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_right d h) _)
  cases curvLo with
  | ofNat c =>
    cases c with
    | zero => exact Int.ofNat_le.mpr hlin
    | succ c' =>
      dsimp only [Cert.bound1dNat]
      rw [ble_min_nat, ble_min_nat]
      have hsq : Nat.div (Nat.add 99999999 (Nat.mul a1 a1)) 100000000 ≤
          Nat.div (Nat.add 99999999 (Nat.mul a2 a2)) 100000000 :=
        Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul h h) _)
      have hv : Cert.cdivNat (Nat.mul 100000000 (Nat.div (Nat.add 99999999 (Nat.mul a1 a1))
            100000000)) (Nat.mul 4 (Nat.succ c')) ≤
          Cert.cdivNat (Nat.mul 100000000 (Nat.div (Nat.add 99999999 (Nat.mul a2 a2))
            100000000)) (Nat.mul 4 (Nat.succ c')) :=
        Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsq) _)
      exact min_le_min (Int.ofNat_le.mpr hlin) (Int.ofNat_le.mpr hv)
  | negSucc ck =>
    exact Int.ofNat_le.mpr (Nat.add_le_add_right hlin _)

private theorem valI_ofNat_add (u v : Nat) :
    valI (.ofNat (Nat.add u v)) = valI (.ofNat u) + valI (.ofNat v) := by
  rw [← valI_add]
  rfl

private theorem bound1dPt_sound {sl curvLo dmaxHi : Int} {δ A : ℝ}
    (hδ : |δ| ≤ valI dmaxHi) (hdmax : 0 ≤ dmaxHi) (hA : valI curvLo ≤ A) :
    valI sl * δ - A * δ ^ 2 ≤ valI (Cert.bound1dPt sl curvLo dmaxHi) := by
  cases dmaxHi with
  | negSucc _ =>
    simp only [Int.negSucc_eq] at hdmax
    omega
  | ofNat d =>
  dsimp only [Cert.bound1dPt]
  set a := Int.natAbs sl
  -- Linear term bound `valI sl * δ ≤ |valI sl| * |δ| ≤ ⌈a * d / 10 ^ 8⌉`.
  have habs_sl : |valI sl| = valI (.ofNat a) := by
    unfold valI
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100000000), ← Int.cast_abs,
      Int.abs_eq_natAbs, Int.ofNat_eq_natCast]
  have hsl_nn : 0 ≤ valI (.ofNat a) := habs_sl ▸ abs_nonneg _
  have hlin_real : valI sl * δ ≤ valI (.ofNat a) * |δ| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, habs_sl])
  have hlin_hi : valI (.ofNat a) * |δ| ≤
      valI (.ofNat (Nat.div (Nat.add 99999999 (Nat.mul a d)) 100000000)) :=
    (mul_le_mul_of_nonneg_left hδ hsl_nn).trans (valI_le_nat_cdiv_scale a d)
  -- Dispatch on the sign of the curvature lower bound `curvLo`.
  cases curvLo with
  | ofNat c =>
    cases c with
    | zero =>
      change _ ≤ valI (.ofNat (Nat.div (Nat.add 99999999 (Nat.mul a d)) 100000000))
      have hA_nn : 0 ≤ A := valI_zero ▸ hA
      nlinarith [sq_nonneg δ, hlin_real, hlin_hi]
    | succ c' =>
      dsimp only [Cert.bound1dNat]
      rw [ble_min_nat, valI_min]
      have hA_pos : 0 < A := (valI_pos (Int.natCast_pos.mpr c'.succ_pos)).trans_le hA
      refine le_min (by nlinarith [sq_nonneg δ, hlin_real, hlin_hi]) ?_
      have hvert : valI (.ofNat a) * |δ| - A * δ ^ 2 ≤ (valI (.ofNat a)) ^ 2 / (4 * A) := by
        rw [le_div_iff₀ (by positivity), ← sq_abs δ]
        nlinarith [sq_nonneg (2 * A * |δ| - valI (.ofNat a))]
      have hsq : (valI (.ofNat a)) ^ 2 ≤
          valI (.ofNat (Nat.div (Nat.add 99999999 (Nat.mul a a)) 100000000)) :=
        (sq (valI (.ofNat a))).symm ▸ valI_le_nat_cdiv_scale a a
      have hc4_pos : 0 < Nat.mul 4 (Nat.succ c') := Nat.mul_pos (by decide) c'.succ_pos
      have h4eq : valI (.ofNat (Nat.mul 4 (Nat.succ c'))) = 4 * valI (.ofNat (Nat.succ c')) := by
        unfold valI
        simp only [Int.ofNat_eq_natCast, Nat.mul_eq]
        push_cast
        ring
      have hdiv_ge := divPos_hi_ge (a1 := .ofNat (Nat.div (Nat.add 99999999 (Nat.mul a a))
        100000000)) hc4_pos hc4_pos hsq ⟨h4eq.le, h4eq.symm.le⟩
      dsimp only at hdiv_ge
      have hA4 : (valI (.ofNat a)) ^ 2 / (4 * A) ≤
          (valI (.ofNat a)) ^ 2 / (4 * valI (.ofNat (Nat.succ c'))) :=
        div_le_div_of_nonneg_left (sq_nonneg _)
          (mul_pos (by norm_num) (valI_pos (Int.natCast_pos.mpr c'.succ_pos))) (by linarith)
      exact le_trans (by linarith [hlin_real, hvert]) (hA4.trans hdiv_ge)
  | negSucc ck =>
    dsimp only [Cert.bound1dNat]
    rw [valI_ofNat_add]
    have hnegA : -A ≤ valI (.ofNat (Nat.add ck 1)) := by
      have := valI_negSucc_eq ck ▸ hA
      linarith
    have hsq_le : δ ^ 2 ≤ valI (.ofNat (Nat.div (Nat.add 99999999 (Nat.mul d d)) 100000000)) :=
      (sq_abs δ ▸ pow_le_pow_left₀ (abs_nonneg δ) hδ 2).trans
        ((sq (valI (.ofNat d))).symm ▸ valI_le_nat_cdiv_scale d d)
    have hq_hi := (mul_le_mul hnegA hsq_le (sq_nonneg δ)
      (valI_nonneg (Int.natCast_nonneg _))).trans (valI_le_nat_cdiv_scale _ _)
    linarith [hlin_real, hlin_hi, hq_hi]

theorem bound1dIv_sound {sl curv : Cert.Ival} {dmaxHi : Int} {s A δ : ℝ}
    (hs : MemI s sl) (hA : MemI A curv) (hδ : |δ| ≤ valI dmaxHi) (hdmax : 0 ≤ dmaxHi) :
    s * δ - A * δ ^ 2 ≤ valI (Cert.bound1dIv sl curv dmaxHi) := by
  cases dmaxHi with
  | negSucc _ =>
    simp only [Int.negSucc_eq] at hdmax
    omega
  | ofNat d =>
  have hmax : Cert.bound1dIv sl curv (.ofNat d) =
      max (Cert.bound1dPt sl.lo curv.lo (.ofNat d)) (Cert.bound1dPt sl.hi curv.lo (.ofNat d)) := by
    dsimp only [Cert.bound1dIv]
    cases h : Nat.ble (Int.natAbs sl.lo) (Int.natAbs sl.hi) <;>
      simp only [Bool.eq_false_iff, ne_eq, Nat.ble_eq, Nat.not_le] at h
    · exact (max_eq_left (bound1dPt_mono_natAbs h.le)).symm
    · exact (max_eq_right (bound1dPt_mono_natAbs h)).symm
  rw [hmax, valI_max]
  rcases le_or_gt 0 δ with h0 | h0
  · exact le_trans (by nlinarith [hs.le_hi])
      ((bound1dPt_sound hδ hdmax hA.lo_le (sl := sl.hi)).trans (le_max_right _ _))
  · exact le_trans (by nlinarith [hs.lo_le])
      ((bound1dPt_sound hδ hdmax hA.lo_le (sl := sl.lo)).trans (le_max_left _ _))

end Cslib.Circuits.Frontier.Gaussian.PairBound.Majorant
