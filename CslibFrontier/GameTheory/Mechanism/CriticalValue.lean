/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.ENNReal.Real
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.Linarith

/-!
# Critical-value characterization for 0-1 mechanisms

This module provides the shared single-agent characterization of dominant-strategy incentive
compatibility (DSIC) for deterministic 0-1 allocation curves with a preordered non-value qualifying
component. Holding all other agents' reports fixed, an agent reports a qualifying parameter `q : Q`
(ordered so larger `q` is more favorable) together with a nonnegative value `v : ℝ`, and is either
served (`served q v`) or not (`¬ served q v`), paying `pay q v`.

This original shared infrastructure unifies three mechanism-design models in this library:

* **Single-parameter 0-1 auctions** (`CslibFrontier.GameTheory.Mechanism.CriticalBid`): `Q = Unit`
  ([Myerson1981]; [Roughgarden2013CS364A], Lecture 4, §1.3).
* **Single-minded combinatorial auctions**
  (`CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.SingleMinded`): `Q = (Finset M)ᵒᵈ`
  ordered by reverse bundle inclusion `S₂ ⊆ S₁` ([BlumrosenNisan2007], Lemma 11.9).
* **Online mechanisms** (`CslibFrontier.GameTheory.Mechanism.Online.Basic`): `Q` is the preorder of
  valid time windows `[a, d]` ordered by interval inclusion `[a₁, d₁] ⊆ [a₂, d₂]`
  ([Parkes2007], §16.3.1, locator not verified against primary PDF).

The real critical value `criticalVal served q : ℝ` is the infimum of nonnegative winning values
(defaulting to `0` when empty), while `ecriticalVal served q : ℝ≥0∞` is the extended critical value
(defaulting to `⊤` when empty). Whenever `q` can win at some nonnegative value, they coincide via
`ecriticalVal_eq_ofReal` and `ecriticalVal_toReal` (whereas when the winning set is empty,
`ecriticalVal served q = ⊤` while `criticalVal served q = 0`).

## Main definitions

* `criticalVal`, `ecriticalVal`: real and extended-nonnegative-real critical values of a binary
  allocation curve `served : Q → ℝ → Prop`.
* `IsMonotone`: weak (strict-value) monotonicity in `(q, v)`.
* `criticalPay`, `utility`, `HasCriticalPay`, `IsLoserZero`, `IsNPT`, `IsIR`, `IsDSIC`,
  `IsFullDSIC`: canonical critical-value payment, single-agent quasilinear utility, and
  truthfulness predicates.

## Main results

* `criticalVal_eq_of_threshold`, `ecriticalVal_eq_ofReal`, `ecriticalVal_toReal`,
  `ecriticalVal_eq_of_threshold`: threshold characterizations and the `ℝ≥0∞` ↔ `ℝ` bridge.
* `served_of_ecriticalVal_lt`, `served_of_criticalVal_lt`, `ecriticalVal_antitone`: threshold
  crossing and antitonicity in the qualifying parameter `q`.
* `isNPT_of_hasCriticalPay`, `isIR_of_hasCriticalPay`, `isDSIC_of_isMonotone`,
  `isFullDSIC_of_isMonotone`, `isIR_criticalPay`, `isDSIC_criticalPay`: sufficiency of monotonicity
  and critical-value payments.
* `isMonotone_of_isDSIC`, `isMonotone_of_isFullDSIC`, `hasCriticalPay_of_isDSIC`: necessity of
  monotonicity and uniqueness of critical-value payments.

## References

* [R. B. Myerson, *Optimal Auction Design*][Myerson1981]
* [T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes][Roughgarden2013CS364A]
* [L. Blumrosen and N. Nisan, *Combinatorial Auctions*][BlumrosenNisan2007]
* [D. C. Parkes, *Online Mechanisms*][Parkes2007]
-/

open scoped ENNReal

public section

namespace Cslib.GameTheory.CriticalValue

variable {Q : Type*}

/-! ### Critical values and monotonicity -/

/-- The real critical value of a binary allocation curve `served` at qualifying parameter `q`:
the infimum of all nonnegative values `z` at which `served q z` holds (`0` if empty). -/
@[expose] noncomputable def criticalVal (served : Q → ℝ → Prop) (q : Q) : ℝ :=
  sInf {z : ℝ | 0 ≤ z ∧ served q z}

/-- The extended critical value of a binary allocation curve `served` at qualifying parameter `q`
in `ℝ≥0∞`: the infimum of `ENNReal.ofReal z` over nonnegative `z` with `served q z` (`⊤` if
empty). -/
@[expose] noncomputable def ecriticalVal (served : Q → ℝ → Prop) (q : Q) : ℝ≥0∞ :=
  sInf {v : ℝ≥0∞ | ∃ z, 0 ≤ z ∧ ENNReal.ofReal z = v ∧ served q z}

/-- Weak (strict-value) monotonicity of a binary allocation curve: winning at `(q₁, v₁)` with
`0 ≤ v₁` is preserved by any more favorable qualifying parameter `q₁ ≤ q₂` and strictly higher
value `v₁ < v₂`. -/
@[expose] def IsMonotone [Preorder Q] (served : Q → ℝ → Prop) : Prop :=
  ∀ ⦃q₁ q₂ : Q⦄ ⦃v₁ v₂ : ℝ⦄, 0 ≤ v₁ → q₁ ≤ q₂ → v₁ < v₂ → served q₁ v₁ → served q₂ v₂

/-- Every real critical value is nonnegative. -/
theorem criticalVal_nonneg (served : Q → ℝ → Prop) (q : Q) : 0 ≤ criticalVal served q :=
  Real.sInf_nonneg fun _ hz => hz.1

/-- Any nonnegative winning value upper-bounds the real critical value. -/
theorem criticalVal_le {served : Q → ℝ → Prop} {q : Q} {v : ℝ} (hv : 0 ≤ v) (h : served q v) :
    criticalVal served q ≤ v :=
  csInf_le ⟨0, fun _ hw => hw.1⟩ ⟨hv, h⟩

/-- If `q` is served at every value strictly above `t ≥ 0` and only at values at least `t`, then
`criticalVal served q = t`. -/
theorem criticalVal_eq_of_threshold {served : Q → ℝ → Prop} {q : Q} {t : ℝ} (ht : 0 ≤ t)
    (hlt : ∀ z, t < z → served q z) (hle : ∀ z, 0 ≤ z → served q z → t ≤ z) :
    criticalVal served q = t :=
  le_antisymm
    (csInf_Ioi (a := t) ▸ csInf_le_csInf ⟨0, fun _ hw => hw.1⟩ Set.nonempty_Ioi
      fun z hz => ⟨ht.trans hz.le, hlt z hz⟩)
    (le_csInf ⟨t + 1, by linarith, hlt _ (by linarith)⟩ fun z hz => hle z hz.1 hz.2)

private theorem ecriticalVal_le {served : Q → ℝ → Prop} {q : Q} {v : ℝ} (hv : 0 ≤ v)
    (h : served q v) : ecriticalVal served q ≤ ENNReal.ofReal v :=
  sInf_le ⟨v, hv, rfl, h⟩

/-- Whenever `q` is served at some nonnegative value, the extended critical value equals the
`ENNReal.ofReal` embedding of the real critical value. -/
theorem ecriticalVal_eq_ofReal {served : Q → ℝ → Prop} {q : Q}
    (hne : ∃ v, 0 ≤ v ∧ served q v) :
    ecriticalVal served q = ENNReal.ofReal (criticalVal served q) := by
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨v₀, hv₀⟩ := hne
    obtain ⟨z, ⟨hz0, hzw⟩, hzlt⟩ := exists_lt_of_csInf_lt
      (⟨v₀, hv₀⟩ : {z : ℝ | 0 ≤ z ∧ served q z}.Nonempty)
      (lt_add_of_pos_right (criticalVal served q) (NNReal.coe_pos.mpr hε))
    have := criticalVal_nonneg served q
    refine (ecriticalVal_le hz0 hzw).trans ?_
    ennreal_to_real using hzlt.le
  · exact le_sInf fun _ ⟨z, hz, heq, hwin⟩ =>
      heq ▸ ENNReal.ofReal_le_ofReal (criticalVal_le hz hwin)

/-- Whenever `q` is served at some nonnegative value, taking `.toReal` of the extended critical
value recovers the real critical value. When the winning set is empty, `ecriticalVal served q = ⊤`
whereas `criticalVal served q = 0`, so this identity requires a winning witness rather than relying
on the junk-value collision `ENNReal.toReal ⊤ = 0 = Real.sInf ∅`. -/
theorem ecriticalVal_toReal {served : Q → ℝ → Prop} {q : Q}
    (hne : ∃ v, 0 ≤ v ∧ served q v) :
    (ecriticalVal served q).toReal = criticalVal served q := by
  rw [ecriticalVal_eq_ofReal hne, ENNReal.toReal_ofReal (criticalVal_nonneg served q)]

/-- If `q` is served at every nonnegative value strictly above `t ≥ 0` and only at values at least
`t`, then `ecriticalVal served q = ENNReal.ofReal t`. -/
theorem ecriticalVal_eq_of_threshold {served : Q → ℝ → Prop} {q : Q} {t : ℝ} (ht : 0 ≤ t)
    (hlt : ∀ z, 0 ≤ z → t < z → served q z) (hle : ∀ z, 0 ≤ z → served q z → t ≤ z) :
    ecriticalVal served q = ENNReal.ofReal t := by
  rw [ecriticalVal_eq_ofReal ⟨t + 1, by linarith, hlt _ (by linarith) (by linarith)⟩,
    criticalVal_eq_of_threshold ht (fun z hz => hlt z (ht.trans hz.le) hz) hle]

-- Boundary witness: on an empty winning set, `ecriticalVal` is `⊤` while `criticalVal` is `0`;
-- on a nonempty threshold curve `v ≥ 1`, `ecriticalVal_eq_ofReal` and `ecriticalVal_toReal` match.
private example :
    let never : Unit → ℝ → Prop := fun _ _ => False
    let atLeastOne : Unit → ℝ → Prop := fun _ v => (1 : ℝ) ≤ v
    ecriticalVal never () = ⊤ ∧
    criticalVal never () = 0 ∧
    ecriticalVal atLeastOne () = ENNReal.ofReal 1 ∧
    criticalVal atLeastOne () = 1 ∧
    (ecriticalVal atLeastOne ()).toReal = criticalVal atLeastOne () := by
  refine ⟨?_, ?_, ?_, ?_, ecriticalVal_toReal ⟨1, zero_le_one, le_rfl⟩⟩
  · simp [ecriticalVal]
  · simp [criticalVal]
  · exact ecriticalVal_eq_of_threshold zero_le_one (fun _ _ h => h.le) (fun _ _ h => h)
  · exact criticalVal_eq_of_threshold zero_le_one (fun _ h => h.le) (fun _ _ h => h)

section Monotone

variable [Preorder Q]

/-- For a monotone allocation curve, any value strictly above the extended critical value is
served. -/
theorem served_of_ecriticalVal_lt {served : Q → ℝ → Prop} (hmono : IsMonotone served) {q : Q}
    {v : ℝ} (hlt : ecriticalVal served q < ENNReal.ofReal v) : served q v := by
  obtain ⟨_, ⟨z, hz, rfl, hwin⟩, hw⟩ := sInf_lt_iff.mp hlt
  exact hmono hz le_rfl ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hz).mp hw) hwin

/-- For a monotone allocation curve under which `q` wins at some nonnegative value `w`, every value
strictly above `criticalVal served q` is served. -/
theorem served_of_criticalVal_lt {served : Q → ℝ → Prop} (hmono : IsMonotone served) {q : Q}
    {w v : ℝ} (hw : 0 ≤ w) (hwin : served q w) (hlt : criticalVal served q < v) : served q v :=
  served_of_ecriticalVal_lt hmono <| by
    rw [ecriticalVal_eq_ofReal ⟨w, hw, hwin⟩]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (criticalVal_nonneg served q)).mpr hlt

/-- For a monotone allocation curve, the extended critical value is antitone in the qualifying
parameter `q`. -/
theorem ecriticalVal_antitone {served : Q → ℝ → Prop} (hmono : IsMonotone served) :
    Antitone (ecriticalVal served) := by
  intro q₁ q₂ hq
  refine le_sInf fun _ ⟨r, hr, heq, hwin⟩ => heq ▸ ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hrε : 0 ≤ r + (ε : ℝ) := add_nonneg hr ε.coe_nonneg
  simpa only [ENNReal.ofReal_add hr ε.coe_nonneg, ENNReal.ofReal_coe_nnreal] using
    ecriticalVal_le hrε (hmono hr hq (lt_add_of_pos_right r (NNReal.coe_pos.mpr hε)) hwin)

private theorem criticalVal_antitone {served : Q → ℝ → Prop} (hmono : IsMonotone served)
    {q₁ q₂ : Q} (hq : q₁ ≤ q₂) {v₁ : ℝ} (hv₁ : 0 ≤ v₁) (hwin : served q₁ v₁) :
    criticalVal served q₂ ≤ criticalVal served q₁ := by
  have hne₁ : ∃ v, 0 ≤ v ∧ served q₁ v := ⟨v₁, hv₁, hwin⟩
  have hne₂ : ∃ v, 0 ≤ v ∧ served q₂ v :=
    ⟨v₁ + 1, add_nonneg hv₁ zero_le_one, hmono hv₁ hq (lt_add_one v₁) hwin⟩
  rw [← ecriticalVal_toReal hne₂, ← ecriticalVal_toReal hne₁]
  exact ENNReal.toReal_mono (ecriticalVal_eq_ofReal hne₁ ▸ ENNReal.ofReal_ne_top)
    (ecriticalVal_antitone hmono hq)

end Monotone

/-! ### Single-agent utility, IR, NPT, and DSIC characterization -/

open Classical in
/-- Canonical critical-value payment curve: winners pay `criticalVal served q`, losers pay `0`. -/
@[expose] noncomputable def criticalPay (served : Q → ℝ → Prop) (q : Q) (v : ℝ) : ℝ :=
  if served q v then criticalVal served q else 0

/-- Winners on nonnegative values are charged their critical value. -/
@[expose] def HasCriticalPay (served : Q → ℝ → Prop) (pay : Q → ℝ → ℝ) : Prop :=
  ∀ q ⦃v : ℝ⦄, 0 ≤ v → served q v → pay q v = criticalVal served q

/-- Losers on nonnegative values pay zero. -/
@[expose] def IsLoserZero (served : Q → ℝ → Prop) (pay : Q → ℝ → ℝ) : Prop :=
  ∀ q ⦃v : ℝ⦄, 0 ≤ v → ¬ served q v → pay q v = 0

/-- No positive transfers on nonnegative values: every payment is nonnegative. -/
@[expose] def IsNPT (pay : Q → ℝ → ℝ) : Prop :=
  ∀ q ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ pay q v

private theorem isLoserZero_criticalPay (served : Q → ℝ → Prop) :
    IsLoserZero served (criticalPay served) := fun _ _ _ h => ite_eq_right h

private theorem hasCriticalPay_criticalPay (served : Q → ℝ → Prop) :
    HasCriticalPay served (criticalPay served) := fun _ _ _ h => ite_eq_left h

/-- Charging losers `0` and winners their critical value gives nonnegative payments. -/
theorem isNPT_of_hasCriticalPay {served : Q → ℝ → Prop} {pay : Q → ℝ → ℝ}
    (hlz : IsLoserZero served pay) (hcrit : HasCriticalPay served pay) : IsNPT pay := by
  intro q v hv
  by_cases h : served q v
  · rw [hcrit q hv h]; exact criticalVal_nonneg served q
  · rw [hlz q hv h]

section Characterization

variable [Preorder Q]

open Classical in
/-- Quasilinear utility of an agent with true type `(q_true, v_true)` reporting `(q_rep, v_rep)`:
the agent receives `v_true` if served on a qualifying report `q_rep ≤ q_true` and `0` otherwise,
minus `pay q_rep v_rep`. -/
@[expose] noncomputable def utility (served : Q → ℝ → Prop) (pay : Q → ℝ → ℝ)
    (q_true : Q) (v_true : ℝ) (q_rep : Q) (v_rep : ℝ) : ℝ :=
  (if served q_rep v_rep ∧ q_rep ≤ q_true then v_true else 0) - pay q_rep v_rep

/-- Ex-post individual rationality: truthful reporting yields nonnegative utility. -/
@[expose] def IsIR (served : Q → ℝ → Prop) (pay : Q → ℝ → ℝ) : Prop :=
  ∀ q ⦃v : ℝ⦄, 0 ≤ v → 0 ≤ utility served pay q v q v

/-- Dominant-strategy incentive compatibility over valid qualifying misreports `q_rep ≤ q_true`. -/
@[expose] def IsDSIC (served : Q → ℝ → Prop) (pay : Q → ℝ → ℝ) : Prop :=
  ∀ q_true q_rep ⦃v_true v_rep : ℝ⦄, 0 ≤ v_true → 0 ≤ v_rep → q_rep ≤ q_true →
    utility served pay q_true v_true q_rep v_rep ≤ utility served pay q_true v_true q_true v_true

/-- Dominant-strategy incentive compatibility over arbitrary qualifying misreports `q_rep : Q`
(where winning on `¬ q_rep ≤ q_true` realizes value `0`). -/
@[expose] def IsFullDSIC (served : Q → ℝ → Prop) (pay : Q → ℝ → ℝ) : Prop :=
  ∀ q_true q_rep ⦃v_true v_rep : ℝ⦄, 0 ≤ v_true → 0 ≤ v_rep →
    utility served pay q_true v_true q_rep v_rep ≤ utility served pay q_true v_true q_true v_true

/-- Full-misreport DSIC implies valid-misreport DSIC. -/
theorem IsFullDSIC.isDSIC {served : Q → ℝ → Prop} {pay : Q → ℝ → ℝ}
    (h : IsFullDSIC served pay) : IsDSIC served pay :=
  fun q_true q_rep _ _ hvt hvr _ => h q_true q_rep hvt hvr

/-- Charging losers `0` and winners their critical value is individually rational. -/
theorem isIR_of_hasCriticalPay {served : Q → ℝ → Prop} {pay : Q → ℝ → ℝ}
    (hlz : IsLoserZero served pay) (hcrit : HasCriticalPay served pay) : IsIR served pay := by
  intro q v hv
  by_cases h : served q v
  · simp only [utility, h, le_refl, and_self, ↓reduceIte, hcrit q hv h, sub_nonneg]
    exact criticalVal_le hv h
  · simp only [utility, h, false_and, ↓reduceIte, hlz q hv h, sub_zero, le_refl]

/-- The canonical critical-value payment is individually rational. -/
theorem isIR_criticalPay (served : Q → ℝ → Prop) : IsIR served (criticalPay served) :=
  isIR_of_hasCriticalPay (isLoserZero_criticalPay served) (hasCriticalPay_criticalPay served)

/-- Sufficiency of monotonicity and critical-value payments for valid-misreport DSIC. -/
theorem isDSIC_of_isMonotone {served : Q → ℝ → Prop} {pay : Q → ℝ → ℝ}
    (hmono : IsMonotone served) (hlz : IsLoserZero served pay)
    (hcrit : HasCriticalPay served pay) : IsDSIC served pay := by
  intro q_true q_rep v_true v_rep hvt hvr hq
  have hir : 0 ≤ utility served pay q_true v_true q_true v_true :=
    isIR_of_hasCriticalPay hlz hcrit q_true hvt
  by_cases hrep : served q_rep v_rep
  · have hcv_le : criticalVal served q_true ≤ criticalVal served q_rep :=
      criticalVal_antitone hmono hq hvr hrep
    have hutil_rep : utility served pay q_true v_true q_rep v_rep =
        v_true - criticalVal served q_rep := by
      simp only [utility, hrep, hq, and_self, ↓reduceIte, hcrit q_rep hvr hrep]
    rw [hutil_rep]
    by_cases htrue : served q_true v_true
    · simp only [utility, htrue, le_refl, and_self, ↓reduceIte, hcrit q_true hvt htrue]
      exact sub_le_sub_left hcv_le v_true
    · have hle_cv : v_true ≤ criticalVal served q_true := le_of_not_gt fun hlt =>
        htrue (served_of_criticalVal_lt hmono (add_nonneg hvr zero_le_one)
          (hmono hvr hq (lt_add_one v_rep) hrep) hlt)
      simp only [utility, htrue, false_and, ↓reduceIte, hlz q_true hvt htrue, sub_zero]
      exact sub_nonpos.mpr (hle_cv.trans hcv_le)
  · simp only [utility, hrep, false_and, ↓reduceIte, hlz q_rep hvr hrep, sub_zero]
    exact hir

/-- The canonical critical-value payment of a monotone allocation curve is DSIC. -/
theorem isDSIC_criticalPay {served : Q → ℝ → Prop} (hmono : IsMonotone served) :
    IsDSIC served (criticalPay served) :=
  isDSIC_of_isMonotone hmono (isLoserZero_criticalPay served) (hasCriticalPay_criticalPay served)

/-- Sufficiency of monotonicity and critical-value payments for full-misreport DSIC. -/
theorem isFullDSIC_of_isMonotone {served : Q → ℝ → Prop} {pay : Q → ℝ → ℝ}
    (hmono : IsMonotone served) (hlz : IsLoserZero served pay)
    (hcrit : HasCriticalPay served pay) : IsFullDSIC served pay := by
  intro q_true q_rep v_true v_rep hvt hvr
  by_cases hq : q_rep ≤ q_true
  · exact isDSIC_of_isMonotone hmono hlz hcrit q_true q_rep hvt hvr hq
  · simp only [utility, hq, and_false, ↓reduceIte, zero_sub]
    exact (neg_nonpos.mpr (isNPT_of_hasCriticalPay hlz hcrit q_rep hvr)).trans
      (isIR_of_hasCriticalPay hlz hcrit q_true hvt)

/-- Necessity of weak monotonicity for valid-misreport DSIC, individually rational, loser-zero
mechanisms. -/
theorem isMonotone_of_isDSIC {served : Q → ℝ → Prop} {pay : Q → ℝ → ℝ}
    (hdsic : IsDSIC served pay) (hir : IsIR served pay) (hlz : IsLoserZero served pay) :
    IsMonotone served := by
  intro q₁ q₂ v₁ v₂ hv₁ hq hlt hwin₁
  have hv₂ : 0 ≤ v₂ := hv₁.trans hlt.le
  by_contra hlose₂
  have hir₁ := hir q₁ hv₁
  have hds := hdsic q₂ q₁ hv₂ hv₁ hq
  simp only [utility, hwin₁, hlose₂, hq, le_refl, and_self, false_and, ↓reduceIte,
    hlz q₂ hv₂ hlose₂] at hir₁ hds
  linarith

/-- Necessity of weak monotonicity for full-misreport DSIC, loser-zero mechanisms (no `IsIR`
hypothesis is required, since deviating to a losing report already bounds truthful utility below
by `0`). -/
theorem isMonotone_of_isFullDSIC {served : Q → ℝ → Prop} {pay : Q → ℝ → ℝ}
    (hdsic : IsFullDSIC served pay) (hlz : IsLoserZero served pay) :
    IsMonotone served := by
  intro q₁ q₂ v₁ v₂ hv₁ hq hlt hwin₁
  have hv₂ : 0 ≤ v₂ := hv₁.trans hlt.le
  by_contra hlose₂
  have h1 := hdsic q₁ q₂ hv₁ hv₂
  have h2 := hdsic q₂ q₁ hv₂ hv₁
  simp only [utility, hwin₁, hlose₂, hq, le_refl, and_self, false_and, ↓reduceIte,
    hlz q₂ hv₂ hlose₂] at h1 h2
  linarith

/-- Uniqueness of critical-value payments: every valid-misreport DSIC, IR, NPT, loser-zero
mechanism charges winners their critical value. -/
theorem hasCriticalPay_of_isDSIC {served : Q → ℝ → Prop} {pay : Q → ℝ → ℝ}
    (hdsic : IsDSIC served pay) (hir : IsIR served pay) (hnpt : IsNPT pay)
    (hlz : IsLoserZero served pay) : HasCriticalPay served pay := by
  intro q v hv hwin
  apply le_antisymm
  · refine le_csInf ⟨v, hv, hwin⟩ fun x ⟨hx0, hxwin⟩ => ?_
    have h1 := hdsic q q hx0 hv le_rfl
    have h2 := hdsic q q hv hx0 le_rfl
    have hir_x := hir q hx0
    simp only [utility, hwin, hxwin, le_refl, and_self, ↓reduceIte] at h1 h2 hir_x
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hpe : 0 ≤ pay q v + ε := add_nonneg (hnpt q hv) hε.le
    refine criticalVal_le hpe ?_
    by_contra hlose
    have hds := hdsic q q hpe hv le_rfl
    simp only [utility, hwin, hlose, le_refl, and_self, false_and, ↓reduceIte,
      hlz q hpe hlose] at hds
    linarith

end Characterization

end Cslib.GameTheory.CriticalValue
