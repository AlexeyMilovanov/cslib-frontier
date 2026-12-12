/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.Computability.WordRAM.Resizable.Randomized
public import CslibFrontier.Computability.WordRAM.WordSize.Oversample.Trial
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.UniformLoopExit
import CslibFrontier.Tactic.SuppCases

/-!
# Dyadic worst-case and Las Vegas distributional specs for `oversampleCode`

Postcondition predicate (`OversamplePost`), output decoder (`oversampleOutFin`), dyadic
worst-case execution (`oversampleCode_execRandBounded_two_pow`), and zero-bias Las Vegas
distributional executions (`oversampleCode_execCodeDistBounded`, `oversampleCode_execCodeDist`,
`oversampleCode_execRCodeDist`).

## Main definitions

* `Cslib.WordRAM.WordSize.OversamplePost`, `oversampleOutFin`.

## Main results

* `oversampleCode_execRandBounded_two_pow`, `oversampleCode_execCodeDistBounded`,
  `oversampleCode_execCodeDist`, `oversampleCode_execRCodeDist`.
-/

public section

namespace Cslib.WordRAM.WordSize

open scoped ENNReal BigOperators
open Cslib (ProbComp)
open Cslib.WordRAM
open Cslib.WordRAM.Resizable
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr value_eq_zero_of_forall
  one_lt_radix radix_fits)
open Cslib.WordRAM.Multiword.Exact

/-! ## Section 5: One-attempt, dyadic worst-case, and full Las Vegas specifications -/

/-- Postcondition satisfied on every output state in the support of `oversampleCode d a`. -/
@[expose] def OversamplePost (d a w₂ : ℕ) (x y : Data (oversampleRegs d a)) : Prop :=
  y.Bounded w₂ ∧ y.mem = x.mem ∧
  (oversampleIn d a).map y.regs = (oversampleIn d a).map x.regs ∧
  Bounded (radix w₂) y (oversampleOut d a) ∧
  value (radix w₂) y (oversampleOut d a) ≤ value (radix w₂) x (oversampleIn d a)

/-- Output residue observation mapping `oversampleOut d a` into `Fin (b + 1)`. -/
@[expose] def oversampleOutFin (d a w₂ b : ℕ) (y : Data (oversampleRegs d a)) : Fin (b + 1) :=
  ⟨value (radix w₂) y (oversampleOut d a) % (b + 1), Nat.mod_lt _ (Nat.succ_pos b)⟩

/-- The accepted-trial probability measure equals `1 - oversampleRejectProb`. -/
theorem trial_accepted_measure {d a w₂ b : ℕ}
    {mt : ProbComp (Data (oversampleRegs d a) × ℕ)}
    (hsup : ∀ u ∈ mt.support,
      value (radix w₂) u.1 (oversampleOut d a) = (drawObs d a w₂ u.1).val % (b + 1) ∧
      (u.1.regs (oversampleDone d a) = 1 ↔
        drawObs d a w₂ u.1 ∈ acceptSet (radix w₂) (oversampleDigits d a) (b + 1)))
    (hlaw : have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
      (Prod.fst <$> mt).eval.map (drawObs d a w₂) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (radix w₂ ^ oversampleDigits d a)))
    (r : Fin (b + 1)) :
    (Prod.fst <$> mt).eval.toOuterMeasure
        {y | y.regs (oversampleDone d a) = 1 ∧ value (radix w₂) y (oversampleOut d a) = r.val} =
      ((radix w₂ ^ oversampleDigits d a / (b + 1) : ℕ) : ℝ≥0∞) /
        ((radix w₂ ^ oversampleDigits d a : ℕ) : ℝ≥0∞) := by
  have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
  have hset : (Prod.fst <$> mt).eval.toOuterMeasure
        {y | y.regs (oversampleDone d a) = 1 ∧ value (radix w₂) y (oversampleOut d a) = r.val} =
      ((Prod.fst <$> mt).eval.map (drawObs d a w₂)).toOuterMeasure
        ((acceptSet (radix w₂) (oversampleDigits d a) (b + 1)).filter fun t =>
          t.val % (b + 1) = r.val) := by
    rw [PMF.toOuterMeasure_map_apply]
    refine Cslib.Probability.PMF.toOuterMeasure_congr_on_support _ fun y hy => ?_
    rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨hov, hiff⟩ := hsup u hu
    simp [hov, hiff]
  rw [hset, hlaw, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin,
    div_eq_mul_inv]
  simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter,
    acceptSet_fiber_card (Nat.succ_pos b)]

/-- Zero-retry worst-case theorem: whenever `b + 1 = 2 ^ t` (with `b < radix w₂ ^ d`),
`oversampleCode d a` finishes on the very first attempt within `oversampleFirstTrySteps d a` steps
and `d + 3 * a` `rand` calls at any memory bound `L`, yielding the exact uniform distribution on
`Fin (b + 1)`. -/
theorem oversampleCode_execRandBounded_two_pow {d a w₂ t L : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a))
    (hpow : value (radix w₂) x (oversampleIn d a) + 1 = 2 ^ t) :
    let b := value (radix w₂) x (oversampleIn d a)
    ∃ m, ExecRandBounded w₂ L (oversampleCode d a) x m ∧
      m.IsQueryBounded (oversampleDigits d a) ∧
      (∀ u ∈ m.support, u.2 ≤ oversampleFirstTrySteps d a ∧ OversamplePost d a w₂ x u.1) ∧
      (Prod.fst <$> m).eval.map (oversampleOutFin d a w₂ b) = (ProbComp.unifFin b).eval := by
  set β := radix w₂
  set K := oversampleDigits d a
  set b := value β x (oversampleIn d a)
  have hβ : 0 < β := Nat.two_pow_pos _
  have hb := value_oversampleIn_lt hin
  have hle : b + 1 ≤ β ^ K :=
    (Nat.succ_le_of_lt hb).trans (Nat.pow_le_pow_right hβ (Nat.le_add_right d _))
  have hmod0 : β ^ K % (b + 1) = 0 :=
    radix_oversample_mod_eq_zero_of_two_pow hpow (hpow ▸ hle)
  have hall_acc (v : Fin (β ^ K)) : v ∈ acceptSet β K (b + 1) := by
    simp only [acceptSet, Finset.mem_univ, Finset.mem_filter, true_and]
    refine (Nat.div_lt_iff_lt_mul (Nat.succ_pos b)).mpr ?_
    have hdm := Nat.div_add_mod (β ^ K) (b + 1)
    rw [hmod0, add_zero, mul_comm] at hdm
    exact hdm.symm ▸ v.isLt
  obtain ⟨z, ⟨ns, hns, hxs⟩, hinv, hdone0⟩ := oversampleSetupCode_exec (a := a) hw₂ hin
  obtain ⟨mt, hmt, hqt, hsupt, hlawt⟩ := oversampleTrialCode_spec (L := L) hw₂ hb hinv
  have hloop := ExecRandBounded.loop_iter (cond := .eq (oversampleDone d a) (osZero d a))
    (by simp [Cond.Holds, hdone0, hinv.zero_eq]) hmt
    (m₂ := fun u => pure (u, 2)) fun u hu => by
      obtain ⟨_, huinv, _, _, _, _, hiff⟩ := hsupt u hu
      exact ExecRandBounded.loop_exit (by
        have h1 : u.1.regs (oversampleDone d a) = 1 := hiff.mpr (hall_acc _)
        simp [Cond.Holds, h1, huinv.zero_eq])
  have hE : (acceptSet β K (b + 1)).Nonempty := ⟨⟨0, pow_pos hβ K⟩, hall_acc _⟩
  let mLoop : ProbComp (Data (oversampleRegs d a) × ℕ) := do
    let z₁ ← mt
    let z₂ ← pure (z₁.1, 2)
    pure (z₂.1, z₁.2 + (z₂.2 + 2))
  have hqLoop : mLoop.IsQueryBounded K := by
    refine (OracleComp.IsCostBounded.bind_on_support hqt (m := 0) fun _ _ => .pure _ 0).mono
      (by omega)
  refine ⟨(fun u => (u.1, ns + u.2)) <$> mLoop,
    ExecRandBounded.seq_of_exec_regOnly (oversampleSetupCode_isRegOnly d a) hxs
      (by simpa only [mLoop, pure_bind, Nat.add_assoc] using hloop),
    (OracleComp.isCostBounded_map_iff _ _ _).mpr hqLoop, fun u hu => ?_, ?_⟩
  · supp_cases hu with ⟨w0, hw0, rfl⟩
    supp_cases hw0 [mLoop] with ⟨v, hv, rfl⟩
    obtain ⟨hvt, hvinv, _, hvob, hvov, _, _⟩ := hsupt v hv
    have hvb : v.1.Bounded w₂ := hmt.toExecRand.bounded (hxs.bounded hxb) hv
    exact ⟨by dsimp [oversampleFirstTrySteps]; omega, hvb, hvinv.mem_eq,
      in_map_eq_of_val hw₂ hin hvinv.in_bounded hvinv.in_val, hvob,
      Nat.le_of_lt_succ (hvov ▸ Nat.mod_lt _ (Nat.succ_pos b))⟩
  · have : NeZero (b + 1) := ⟨Nat.succ_ne_zero b⟩
    have : NeZero (β ^ K) := ⟨(pow_pos hβ K).ne'⟩
    have huniv : acceptSet β K (b + 1) = Finset.univ := Finset.eq_univ_of_forall hall_acc
    have hunif := uniform_acceptSet_mod (Nat.succ_pos b) hle hE
    have huf : Cslib.Probability.PMF.uniformOfFinset (acceptSet β K (b + 1)) hE =
        Cslib.Probability.PMF.uniformOfFintype (Fin (β ^ K)) := by
      ext y
      simp [Cslib.Probability.PMF.uniformOfFinset_apply,
        Cslib.Probability.PMF.uniformOfFintype_apply, huniv]
    rw [huf] at hunif
    rw [ProbComp.eval_unifFin, ← hunif, ← hlawt, PMF.map_comp]
    have hred : (Prod.fst <$> (fun u => (u.1, ns + u.2)) <$> mLoop).eval = (Prod.fst <$> mt).eval :=
      by simp [mLoop]
    rw [hred]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
    rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    ext
    dsimp only [oversampleOutFin, Function.comp_apply]
    rw [(hsupt v hv).2.2.2.2.1, Nat.mod_mod]

private theorem loop_data_setup {d a w₂ : ℕ} {x : Data (oversampleRegs d a)}
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let β := radix w₂
    let K := oversampleDigits d a
    let b := value β x (oversampleIn d a)
    b < β ^ d ∧ b + 1 ≤ β ^ K ∧ (acceptSet β K (b + 1)).Nonempty := by
  have hβ : 0 < radix w₂ := Nat.two_pow_pos _
  have hb := value_oversampleIn_lt hin
  have hle : value (radix w₂) x (oversampleIn d a) + 1 ≤ radix w₂ ^ oversampleDigits d a :=
    (Nat.succ_le_of_lt hb).trans (Nat.pow_le_pow_right hβ (Nat.le_add_right d _))
  exact ⟨hb, hle, ⟨⟨0, pow_pos hβ _⟩, by simp [acceptSet, Nat.div_pos hle (Nat.succ_pos _)]⟩⟩

private theorem expectedSteps_le (d a : ℕ) :
    (oversampleSetupSteps d a : ℝ≥0∞) +
      ((oversampleTrialSteps d a + 2 : ℝ≥0∞) / (1 / 2) + 2) ≤ oversampleExpectedSteps d a := by
  let t : ℝ≥0∞ := (oversampleTrialSteps d a : ℝ≥0∞) + 2
  have hdiv : t / ((1 : ℝ≥0∞) / 2) = 2 * t := by
    rw [one_div, div_eq_mul_inv, inv_inv, mul_comm]
  let s : ℝ≥0∞ := (oversampleSetupSteps d a : ℝ≥0∞)
  have hgoal : (oversampleExpectedSteps d a : ℝ≥0∞) = s + (2 * t + 2) := by
    change ((oversampleSetupSteps d a + 2 * (oversampleTrialSteps d a + 2) + 2 : ℕ) : ℝ≥0∞) = _
    simp only [s, t, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_assoc]
  change s + (t / ((1 : ℝ≥0∞) / 2) + 2) ≤ _
  rw [hdiv, hgoal]

/-- Every trial exits the rejection loop with probability at least `1 / 2`. -/
theorem trial_half_le_exit {d a w₂ b : ℕ} {baseMem : ℕ → ℕ}
    (hb : b < radix w₂ ^ d) {mt : ProbComp (Data (oversampleRegs d a) × ℕ)}
    (hsup : ∀ u ∈ mt.support, OversampleInv d a w₂ b baseMem u.1 ∧
      u.1.regs (oversampleDone d a) ≤ 1 ∧
      (u.1.regs (oversampleDone d a) = 1 ↔
        drawObs d a w₂ u.1 ∈ acceptSet (radix w₂) (oversampleDigits d a) (b + 1)))
    (hlaw : have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
      (Prod.fst <$> mt).eval.map (drawObs d a w₂) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (radix w₂ ^ oversampleDigits d a))) :
    (1 : ℝ≥0∞) / 2 ≤ (Prod.fst <$> mt).eval.toOuterMeasure
      {y | ¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds y} := by
  have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
  have hset : (Prod.fst <$> mt).eval.toOuterMeasure
        {y | ¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds y} =
      ((Prod.fst <$> mt).eval.map (drawObs d a w₂)).toOuterMeasure
        (acceptSet (radix w₂) (oversampleDigits d a) (b + 1) :
          Set (Fin (radix w₂ ^ oversampleDigits d a))) := by
    rw [PMF.toOuterMeasure_map_apply]
    refine Cslib.Probability.PMF.toOuterMeasure_congr_on_support _ fun y hy => ?_
    rw [ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨huinv, hudle, hudiff⟩ := hsup u hu
    change u.1.regs (oversampleDone d a) ≠ u.1.regs (osZero d a) ↔ _
    simp only [Set.mem_preimage, Finset.mem_coe]
    rw [huinv.zero_eq, ← hudiff]
    omega
  rw [hset, hlaw, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin,
    ← div_eq_mul_inv]
  simpa using half_le_accept_prob (a := a) hb

private theorem oversampleTrial_family {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let β := radix w₂
    let K := oversampleDigits d a
    let b := value β x (oversampleIn d a)
    let cond : Cond (oversampleRegs d a) := .eq (oversampleDone d a) (osZero d a)
    let I (z : Data (oversampleRegs d a)) : Prop :=
      z.Bounded w₂ ∧ OversampleInv d a w₂ b x.mem z
    let Q (y : Data (oversampleRegs d a)) : Prop :=
      OversamplePost d a w₂ x y ∧
        value β y (oversampleOut d a) = (drawObs d a w₂ y).val % (b + 1)
    have : NeZero (β ^ K) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
    ∃ (μ_b : Data (oversampleRegs d a) → PMF (Data (oversampleRegs d a)))
      (m_b : Data (oversampleRegs d a) → ProbComp (Data (oversampleRegs d a) × ℕ)),
      (∀ z, I z → ExecRandBounded w₂ 0 (oversampleTrialCode d a) z (m_b z) ∧
        (m_b z).IsQueryBounded K ∧ (Prod.fst <$> m_b z).eval = μ_b z ∧
        ∀ u ∈ (m_b z).support, u.2 ≤ oversampleTrialSteps d a) ∧
      (∀ z, I z → cond.Holds z → ∀ y ∈ (μ_b z).support,
        Probability.PMF.LoopStateInv cond.Holds I Q y ∧
          (¬cond.Holds y ↔ drawObs d a w₂ y ∈ acceptSet β K (b + 1))) ∧
      (∀ z, I z → cond.Holds z → (1 : ℝ≥0∞) / 2 ≤ (μ_b z).toOuterMeasure {y | ¬cond.Holds y}) ∧
      (∀ z, I z → cond.Holds z →
        (μ_b z).map (drawObs d a w₂) = Cslib.Probability.PMF.uniformOfFintype (Fin (β ^ K))) := by
  classical
  set β := radix w₂
  set K := oversampleDigits d a
  set b := value β x (oversampleIn d a)
  have : NeZero (β ^ K) := ⟨(pow_pos (Nat.two_pow_pos _) K).ne'⟩
  have hb := value_oversampleIn_lt hin
  let m_b (z : Data (oversampleRegs d a)) : ProbComp (Data (oversampleRegs d a) × ℕ) :=
    if h : OversampleInv d a w₂ b x.mem z then (oversampleTrialCode_spec (L := 0) hw₂ hb h).choose
    else pure (z, 0)
  have hmb_eq (z : Data (oversampleRegs d a)) (hz : OversampleInv d a w₂ b x.mem z) :
      m_b z = (oversampleTrialCode_spec (L := 0) hw₂ hb hz).choose := by
    simp only [m_b, hz, ↓reduceDIte]
  refine ⟨fun z => (Prod.fst <$> m_b z).eval, m_b, fun z hz => ?_, fun z hz _ y hy => ?_,
    fun z hz _ => ?_, fun z hz _ => ?_⟩
  · have hsp := (oversampleTrialCode_spec (L := 0) hw₂ hb hz.2).choose_spec
    have hm_eq := hmb_eq z hz.2
    exact ⟨hm_eq.symm ▸ hsp.1, hm_eq.symm ▸ hsp.2.1, rfl, fun u hu => (hsp.2.2.1 u (hm_eq ▸ hu)).1⟩
  · have hsp := (oversampleTrialCode_spec (L := 0) hw₂ hb hz.2).choose_spec
    change y ∈ (Prod.fst <$> m_b z).eval.support at hy
    rw [hmb_eq z hz.2, ProbComp.eval_map, PMF.mem_support_map_iff, ProbComp.support_eval] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨_, huinv, _, huob, huov, hudle, hudiff⟩ := hsp.2.2.1 u hu
    have hub : u.1.Bounded w₂ := hsp.1.toExecRand.bounded hz.1 hu
    have hnc : ¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds u.1 ↔
        u.1.regs (oversampleDone d a) = 1 := by
      simp [Cond.Holds, huinv.zero_eq]
      omega
    refine ⟨?_, hnc.trans hudiff⟩
    by_cases hc : (Cond.eq (oversampleDone d a) (osZero d a)).Holds u.1
    · exact Or.inl ⟨hc, hub, huinv⟩
    · exact Or.inr ⟨hc, ⟨hub, huinv.mem_eq,
        in_map_eq_of_val hw₂ hin huinv.in_bounded huinv.in_val, huob,
        Nat.le_of_lt_succ (huov ▸ Nat.mod_lt _ (Nat.succ_pos b))⟩, huov⟩
  · have hsp := (oversampleTrialCode_spec (L := 0) hw₂ hb hz.2).choose_spec
    change (1 : ℝ≥0∞) / 2 ≤ (Prod.fst <$> m_b z).eval.toOuterMeasure _
    rw [hmb_eq z hz.2]
    exact trial_half_le_exit hb (fun u hu => let ⟨_, hi, _, _, _, hd, hf⟩ := hsp.2.2.1 u hu
      ⟨hi, hd, hf⟩) hsp.2.2.2
  · change (Prod.fst <$> m_b z).eval.map (drawObs d a w₂) = _
    rw [hmb_eq z hz.2]
    exact (oversampleTrialCode_spec (L := 0) hw₂ hb hz.2).choose_spec.2.2.2

private theorem oversample_loopExit_map_eq {d a w₂ : ℕ} {x z : Data (oversampleRegs d a)}
    {μ_b : Data (oversampleRegs d a) → PMF (Data (oversampleRegs d a))}
    (hin : Bounded (radix w₂) x (oversampleIn d a))
    (hinv : z.Bounded w₂ ∧ OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem z)
    (hcz : (Cond.eq (oversampleDone d a) (osZero d a)).Holds z)
    (hlinv : ∀ u, (u.Bounded w₂ ∧
        OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem u) →
      (Cond.eq (oversampleDone d a) (osZero d a)).Holds u → ∀ y ∈ (μ_b u).support,
      Probability.PMF.LoopStateInv (Cond.eq (oversampleDone d a) (osZero d a)).Holds
        (fun v => v.Bounded w₂ ∧
          OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem v)
        (fun y => OversamplePost d a w₂ x y ∧ value (radix w₂) y (oversampleOut d a) =
          (drawObs d a w₂ y).val % (value (radix w₂) x (oversampleIn d a) + 1)) y ∧
      (¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds y ↔
        drawObs d a w₂ y ∈ acceptSet (radix w₂) (oversampleDigits d a)
          (value (radix w₂) x (oversampleIn d a) + 1)))
    (hpexit : ∀ u, (u.Bounded w₂ ∧
        OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem u) →
      (Cond.eq (oversampleDone d a) (osZero d a)).Holds u →
      (1 : ℝ≥0∞) / 2 ≤ (μ_b u).toOuterMeasure
        {y | ¬(Cond.eq (oversampleDone d a) (osZero d a)).Holds y})
    (hlaw : letI : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
      ∀ u, (u.Bounded w₂ ∧
        OversampleInv d a w₂ (value (radix w₂) x (oversampleIn d a)) x.mem u) →
      (Cond.eq (oversampleDone d a) (osZero d a)).Holds u →
      (μ_b u).map (drawObs d a w₂) =
        Cslib.Probability.PMF.uniformOfFintype (Fin (radix w₂ ^ oversampleDigits d a))) :
    let b := value (radix w₂) x (oversampleIn d a)
    (Probability.PMF.loopExit (Cond.eq (oversampleDone d a) (osZero d a)).Holds μ_b z).map
        (oversampleOutFin d a w₂ b) =
      (ProbComp.unifFin b).eval := by
  set b := value (radix w₂) x (oversampleIn d a)
  obtain ⟨-, hle, hE⟩ := loop_data_setup hin
  have hp0 : (0 : ℝ≥0∞) < 1 / 2 := by norm_num
  have : NeZero (radix w₂ ^ oversampleDigits d a) := ⟨(pow_pos (Nat.two_pow_pos _) _).ne'⟩
  have : NeZero (b + 1) := ⟨Nat.succ_ne_zero b⟩
  have hmap := Cslib.Probability.PMF.loopExit_map_eq_uniformOfFinset hE hlinv hlaw hinv hcz
  have hunif : (Cslib.Probability.PMF.uniformOfFinset
      (acceptSet (radix w₂) (oversampleDigits d a) (b + 1)) hE).map
      (fun t => (⟨t.val % (b + 1), Nat.mod_lt t.val (Nat.succ_pos b)⟩ : Fin (b + 1))) =
      Cslib.Probability.PMF.uniformOfFintype (Fin (b + 1)) :=
    uniform_acceptSet_mod (Nat.succ_pos b) hle hE
  dsimp only
  rw [ProbComp.eval_unifFin, ← hunif, ← hmap, PMF.map_comp]
  refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
  ext
  dsimp only [oversampleOutFin, Function.comp_apply]
  have hmod := (Probability.PMF.mem_support_loopExit hp0
    (fun u hu hc v hv => (hlinv u hu hc v hv).1)
    hpexit (Or.inl ⟨hcz, hinv⟩) hy).1.2.2
  rw [hmod, Nat.mod_mod]

private theorem oversampleDist_setup {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let b := value (radix w₂) x (oversampleIn d a)
    let cond : Cond (oversampleRegs d a) := .eq (oversampleDone d a) (osZero d a)
    let I (u : Data (oversampleRegs d a)) : Prop :=
      u.Bounded w₂ ∧ OversampleInv d a w₂ b x.mem u
    let Q (y : Data (oversampleRegs d a)) : Prop :=
      OversamplePost d a w₂ x y ∧
        value (radix w₂) y (oversampleOut d a) = (drawObs d a w₂ y).val % (b + 1)
    ∃ (z : Data (oversampleRegs d a))
      (μ_b : Data (oversampleRegs d a) → PMF (Data (oversampleRegs d a)))
      (m_b : Data (oversampleRegs d a) → ProbComp (Data (oversampleRegs d a) × ℕ)),
      ExecWithin w₂ (oversampleSetupCode d a) x z (oversampleSetupSteps d a) ∧
      I z ∧ cond.Holds z ∧
      (∀ u, I u → ExecRandBounded w₂ 0 (oversampleTrialCode d a) u (m_b u) ∧
        (Prod.fst <$> m_b u).eval = μ_b u ∧
        ProbComp.expect (m_b u) (fun v => (v.2 : ℝ≥0∞)) ≤ oversampleTrialSteps d a) ∧
      (∀ u, I u → cond.Holds u →
        ∀ y ∈ (μ_b u).support, Probability.PMF.LoopStateInv cond.Holds I Q y) ∧
      (∀ u, I u → cond.Holds u → (1 : ℝ≥0∞) / 2 ≤ (μ_b u).toOuterMeasure {y | ¬cond.Holds y}) ∧
      (∀ y ∈ (Probability.PMF.loopExit cond.Holds μ_b z).support, OversamplePost d a w₂ x y) ∧
      (Probability.PMF.loopExit cond.Holds μ_b z).map (oversampleOutFin d a w₂ b) =
        (ProbComp.unifFin b).eval := by
  obtain ⟨z, hz, hinv, hdone0⟩ := oversampleSetupCode_exec (a := a) hw₂ hin
  obtain ⟨μ_b, m_b, hmb, hlinv, hpexit, hlaw⟩ := oversampleTrial_family hw₂ hin
  have hiz : z.Bounded w₂ ∧ _ := ⟨hz.bounded hxb, hinv⟩
  have hcz : (Cond.eq (oversampleDone d a) (osZero d a)).Holds z := by
    simp [Cond.Holds, hdone0, hinv.zero_eq]
  have hinv' := fun u hu hc y hy => (hlinv u hu hc y hy).1
  exact ⟨z, μ_b, m_b, hz, hiz, hcz, fun u hu => ⟨(hmb u hu).1, (hmb u hu).2.2.1,
      (ProbComp.expect_mono_on_support fun v hv =>
        Nat.cast_le.mpr ((hmb u hu).2.2.2 v hv)).trans_eq (ProbComp.expect_const _ _)⟩,
    hinv', hpexit, fun y hy => (Probability.PMF.mem_support_loopExit (by norm_num)
      hinv' hpexit (Or.inl ⟨hcz, hiz⟩) hy).1.2.1,
    oversample_loopExit_map_eq hin hiz hcz hlinv hpexit hlaw⟩

/-- Exact uniformity, zero-memory access boundedness at any frontier `L`, and width-uniform
expected target instruction bound `oversampleExpectedSteps d a` (constant in `w₂` for fixed `d` and
`a`, scaling with `divModSteps (d + 3 * a + 1) (d + 1)`) for `oversampleCode d a` whenever `2 ≤ w₂`
and the input bound limbs are radix-bounded (valid for every `a : ℕ`). -/
theorem oversampleCode_execCodeDistBounded {d a w₂ L : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let b := value (radix w₂) x (oversampleIn d a)
    ∃ μ, ExecCodeDistBounded w₂ L (oversampleCode d a) x μ (oversampleExpectedSteps d a) ∧
      (∀ y ∈ μ.support, OversamplePost d a w₂ x y) ∧
      μ.map (oversampleOutFin d a w₂ b) = (ProbComp.unifFin b).eval := by
  obtain ⟨z, μ_b, m_b, hz, hiz, hcz, hmb, hinv', hpexit, hpost, hlaw⟩ :=
    oversampleDist_setup hw₂ hxb hin
  have hsetup := ExecCodeDistBounded.of_execBounded
    (ExecBounded.of_execWithin_regOnly (L := L) (oversampleSetupCode_isRegOnly d a) hz)
  have hloop := ExecCodeDistBounded.loop_geometric (w := w₂) (L := L)
    (cond := .eq (oversampleDone d a) (osZero d a)) (body := oversampleTrialCode d a) _ _
    (by norm_num) (by norm_num)
    (fun u hu _ => (hmb u hu).2.1 ▸
      (ExecCodeDistBounded.of_execRandBounded (hmb u hu).1).mono_bound (Nat.zero_le L))
    (fun u hu _ => (hmb u hu).2.2) hinv' hpexit (Or.inl ⟨hcz, hiz⟩)
  exact ⟨Probability.PMF.loopExit _ μ_b z,
    (hsetup.seq_pure hloop).mono (expectedSteps_le d a), hpost, hlaw⟩

/-- Exact uniformity and width-uniform expected target instruction bound
`oversampleExpectedSteps d a` (constant in `w₂` for fixed `d` and `a`, scaling with
`divModSteps (d + 3 * a + 1) (d + 1)`) for `oversampleCode d a` whenever `2 ≤ w₂` and the input
bound limbs are radix-bounded (valid for every `a : ℕ`). -/
theorem oversampleCode_execCodeDist {d a w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    {x : Data (oversampleRegs d a)} (hxb : x.Bounded w₂)
    (hin : Bounded (radix w₂) x (oversampleIn d a)) :
    let b := value (radix w₂) x (oversampleIn d a)
    ∃ μ, ExecCodeDist w₂ (oversampleCode d a) x μ (oversampleExpectedSteps d a) ∧
      (∀ y ∈ μ.support, OversamplePost d a w₂ x y) ∧
      μ.map (oversampleOutFin d a w₂ b) = (ProbComp.unifFin b).eval :=
  let ⟨μ, hμ, hpost, hlaw⟩ := oversampleCode_execCodeDistBounded (L := 0) hw₂ hxb hin
  ⟨μ, hμ.toExecCodeDist, hpost, hlaw⟩

/-- Resizable frontier-preserving distributional specification of `oversampleCode d a` (`2 ≤ w₂`,
valid for every `a : ℕ`) at any frontier `x.frontier ≤ L_peak`, requiring only `x.toData.Bounded w₂`
and leaving `frontier` and `mem` untouched across the entire support. -/
theorem oversampleCode_execRCodeDist {d a w₂ L_peak : ℕ} (hw₂ : 2 ≤ w₂)
    {x : RData (oversampleRegs d a)} (hxb : x.toData.Bounded w₂) (hL : x.frontier ≤ L_peak)
    (hin : Bounded (radix w₂) x.toData (oversampleIn d a)) :
    let b := value (radix w₂) x.toData (oversampleIn d a)
    ∃ μ, ExecRCodeDist w₂ (RCode.ofCode (oversampleCode d a)) x μ
        (oversampleExpectedSteps d a) L_peak ∧
      (∀ y ∈ μ.support, y.frontier = x.frontier ∧
        OversamplePost d a w₂ x.toData y.toData) ∧
      μ.map (fun y => oversampleOutFin d a w₂ b y.toData) = (ProbComp.unifFin b).eval := by
  let lift (u : Data (oversampleRegs d a)) : RData (oversampleRegs d a) :=
    ⟨u.regs, u.mem, x.frontier⟩
  obtain ⟨z, μ_b, m_b, hz, hiz, hcz, hmb, hinv', hpexit, hpost, hlaw⟩ :=
    oversampleDist_setup hw₂ hxb hin
  have hsetup : ExecRCodeDist w₂ (RCode.ofCode (oversampleSetupCode d a)) x (PMF.pure (lift z))
      (oversampleSetupSteps d a) L_peak :=
    .of_demonicExec (.of_execBounded hL (Nat.zero_le _)
      (.of_execWithin_regOnly (oversampleSetupCode_isRegOnly d a) hz))
  let IR (u : RData (oversampleRegs d a)) : Prop :=
    (u.toData.Bounded w₂ ∧ OversampleInv d a w₂ (value (radix w₂) x.toData (oversampleIn d a))
      x.toData.mem u.toData) ∧ u.frontier = x.frontier
  let QR (u : RData (oversampleRegs d a)) : Prop :=
    (OversamplePost d a w₂ x.toData u.toData ∧ value (radix w₂) u.toData (oversampleOut d a) =
      (drawObs d a w₂ u.toData).val % (value (radix w₂) x.toData (oversampleIn d a) + 1)) ∧
      u.frontier = x.frontier
  let condR : RData (oversampleRegs d a) → Prop :=
    fun w => (Cond.eq (oversampleDone d a) (osZero d a)).Holds w.toData
  have hinvR : ∀ u, IR u → condR u →
      ∀ v ∈ ((μ_b u.toData).map lift).support, Probability.PMF.LoopStateInv condR IR QR v := by
    rintro u ⟨hu, _⟩ hc v hv
    supp_cases hv with ⟨y, hy, rfl⟩
    exact (hinv' u.toData hu hc y hy).imp (fun ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩)
      (fun ⟨h1, h2⟩ => ⟨h1, h2, rfl⟩)
  have hpR : ∀ u, IR u → condR u →
      (1 / 2 : ℝ≥0∞) ≤ ((μ_b u.toData).map lift).toOuterMeasure {v | ¬condR v} :=
    fun u ⟨hu, _⟩ hc => by
      rw [PMF.toOuterMeasure_map_apply]
      exact hpexit u.toData hu hc
  have hloop := ExecRCodeDist.loop_geometric (w := w₂) (L_peak := L_peak)
    (cond := .eq (oversampleDone d a) (osZero d a))
    (body := RCode.ofCode (oversampleTrialCode d a)) IR QR
    (μ_body := fun u => (μ_b u.toData).map lift)
    (T_body := fun u => ProbComp.expect (m_b u.toData) fun v => (v.2 : ℝ≥0∞))
    (p_exit := 1 / 2) (by norm_num) (by norm_num)
    (fun u ⟨hu, hfr⟩ _ => by
      have hex := ExecRCodeDist.of_execRandBounded (hL_peak := hfr ▸ hL) (Nat.zero_le _)
        (hmb u.toData hu).1
      have hμ : (m_b u.toData).eval.map (fun p => (⟨p.1.regs, p.1.mem, u.frontier⟩ :
          RData (oversampleRegs d a))) = (μ_b u.toData).map lift := by
        rw [← (hmb u.toData hu).2.1, ProbComp.eval_map, PMF.map_comp, hfr]
        rfl
      exact hμ ▸ hex)
    (fun u ⟨hu, _⟩ _ => (hmb u.toData hu).2.2) hinvR hpR
    (fun _ _ ⟨_, hfr⟩ => hfr ▸ hL) (x := lift z) (Or.inl ⟨hcz, hiz, rfl⟩)
  have heq := Probability.PMF.loopExit_map (α := Data (oversampleRegs d a))
    (β := RData (oversampleRegs d a)) (cond := (Cond.eq (oversampleDone d a) (osZero d a)).Holds)
    (cond' := condR) (g := lift) (μ_body := μ_b) (μ_body' := fun u => (μ_b u.toData).map lift)
    (fun _ => Iff.rfl) (fun _ _ => rfl) z
  refine ⟨(Probability.PMF.loopExit _ μ_b z).map lift, (hsetup.seq_pure (heq ▸ hloop)).mono
      (expectedSteps_le d a), fun y hy => ?_, by rwa [PMF.map_comp]⟩
  supp_cases hy with ⟨u, hu, rfl⟩
  exact ⟨rfl, hpost u hu⟩


end Cslib.WordRAM.WordSize
