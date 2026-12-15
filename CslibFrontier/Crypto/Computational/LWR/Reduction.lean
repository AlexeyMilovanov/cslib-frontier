/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWR
public import CslibFrontier.Crypto.Computational.LWR.RoundingBorder
import CslibFrontier.Computability.PolyTime.ZMod.ModulusSwitch
import CslibFrontier.Crypto.Computational.LWE.Module.Native
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Secret-Agnostic Module-LWE to Module-LWR Reduction

This module formalizes Theorem 3.2 of [BanerjeePeikertRosen2012] (Section 3.1, printed
pp. 12–13 / PDF pp. 12–13 in the September 29, 2011 version) in the rank-`d` negacyclic module
setting: for any secret distribution `secret` and any `B`-bounded error distribution `error`,
Module-LWR at modulus `p ≤ q` reduces to Module-LWE at modulus `q` with error law `error`
via the two explicit reductions `ModuleLWR.roundedDistinguisher` and
`ModuleLWR.borderDistinguisher`.

## Main definitions

* `Cslib.Crypto.ModuleLWR.roundedDistinguisher`: Module-LWE distinguisher rounding the target
  vector modulo `p` before calling `D`.
* `Cslib.Crypto.ModuleLWR.borderDistinguisher`: publicly testable `Border_B` distinguisher
  detecting whether any coordinate of `b` lies within `B` of a rounding threshold.

## Main results

* `Cslib.Crypto.ModuleLWR.advantage_le_moduleLWE`: concrete secret-agnostic reduction bound
  `LWR.advantage ≤ LWE.advantage (rounded) + LWE.advantage (border) + 2mnBp/q + mn · unifErr`.
* `Cslib.Crypto.ModuleLWR.isPPT_roundedDistinguisher`,
  `Cslib.Crypto.ModuleLWR.isPPT_borderDistinguisher`: uniform strict PPT certificates for the
  two reduction distinguishers.
* `Cslib.Crypto.decisionModuleLWRWith_of_decisionModuleLWEWith`,
  `Cslib.Crypto.decisionModuleLWR_of_decisionModuleLWE`: asymptotic Module-LWE → Module-LWR
  reductions (`[BanerjeePeikertRosen2012]`, Section 3.1, Theorem 3.2, printed pp. 12–13 /
  PDF pp. 12–13).

## Deviations from [BanerjeePeikertRosen2012]

* Theorem 3.2 is stated in terms of `DecisionModuleLWEWith` / `DecisionModuleLWRWith` over
  `ℤ_q[X] / (X^n + 1)` rather than unstructured `LWE_{n,q,χ}` / `LWR_{n,q,p}` (`n = 1`) or
  `RLWR_{R,q,p}` (`d = 1`), and assumes binary polynomial-time schedules `q, p, B` plus explicit
  negligibility of the border-collision and modulus-switching uniformity terms.
* The rounding-border predicate `IsRoundingBorder q p B` matches `[BanerjeePeikertRosen2012]`'s
  bad event `BAD := ⌊b + [-B, B]⌉_p ≠ {⌊b⌉_p}` (`Section 3.1, Theorem 3.2`, pp. 12–13), with a
  slightly tighter per-coordinate border cardinality bound `2 * B * p / q` in place of
  `(2 * B + 1) * p / q`.
* The concrete error bound handles `B`-bounded errors deterministically on the distribution
  support rather than allowing an extra `negl(n)` error tail above `B`.

## References

* [A. Banerjee, C. Peikert, A. Rosen, *Pseudorandom Functions and
  Lattices*][BanerjeePeikertRosen2012], Section 3.1, Theorem 3.2, printed pp. 12–13 (PDF
  pp. 12–13 in the September 29, 2011 version).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped _root_.Matrix NNReal ENNReal Cslib.Probability.PMF

namespace ModuleLWR

section FixedInstance

variable {m d n q : ℕ} [NeZero q]

/-- Module-LWE distinguisher rounding the target vector from `ZMod q` to `ZMod p` before `D`. -/
@[expose] def roundedDistinguisher (p : ℕ)
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool :=
  fun A b => D A (roundPolyVec p b)

/-- Border event on a Module-LWE target vector: some coordinate lies on the `B`-rounding border. -/
private def HasBorder (q p B : ℕ) (b : Fin m → Fin n → ZMod q) : Prop :=
  ∃ i j, IsRoundingBorder q p B (b i j)

/-- Publicly testable `Border_B` distinguisher for Module-LWE via `lwrIsBorderBool`. -/
@[expose] def borderDistinguisher (p B : ℕ) :
    Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) → ProbComp Bool :=
  fun _ b => pure ((List.ofFn fun c : Fin (m * n) => (flattenPolyVec b c).val).any
    (lwrIsBorderBool q p B))

omit [NeZero q] in
private theorem borderDistinguisher_eq_true_iff {p B : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (b : Fin m → Fin n → ZMod q) :
    (List.ofFn fun c : Fin (m * n) => (flattenPolyVec b c).val).any
        (lwrIsBorderBool q p B) = true ↔ HasBorder q p B b := by
  simp only [List.any_eq_true, List.mem_ofFn, exists_exists_eq_and, HasBorder]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective c
    rw [flattenPolyVec_apply] at hc
    exact ⟨i, j, (lwrIsBorderBool_eq_true_iff hp hpq (b i j)).mp hc⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨finProdFinEquiv (i, j), by
      rw [flattenPolyVec_apply]
      exact (lwrIsBorderBool_eq_true_iff hp hpq (b i j)).mpr hij⟩

private theorem dist_map_roundPolyVec_le (p : ℕ) [NeZero p] :
    dist ((PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).map (roundPolyVec p))
      (PMF.uniformOfFintype (Fin m → Fin n → ZMod p)) ≤
      ((m * n : ℕ) : ℝ) * (if p ∣ q then 0 else (p : ℝ) / q) := by
  let eQ : (Fin m → Fin n → ZMod q) ≃ (Fin (m * n) → ZMod q) :=
    ⟨flattenPolyVec, unflattenPolyVec, unflattenPolyVec_flattenPolyVec,
      flattenPolyVec_unflattenPolyVec⟩
  let eP : (Fin (m * n) → ZMod p) ≃ (Fin m → Fin n → ZMod p) :=
    ⟨unflattenPolyVec, flattenPolyVec, flattenPolyVec_unflattenPolyVec,
      unflattenPolyVec_flattenPolyVec⟩
  have hmapQ : (PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).map (roundPolyVec p) =
      ((PMF.uniformOfFintype (Fin (m * n) → ZMod q)).map
          (fun (v : Fin (m * n) → ZMod q) c => ZMod.modulusSwitch p (v c))).map eP := by
    rw [PMF.map_comp]
    relabel_uniform eQ with v
    funext i j
    simp [eP, eQ, roundPolyVec, unflattenPolyVec, flattenPolyVec_apply]
  have hmapP : PMF.uniformOfFintype (Fin m → Fin n → ZMod p) =
      (PMF.uniformOfFintype (Fin (m * n) → ZMod p)).map eP := by
    rw [← PMF.map_id (PMF.uniformOfFintype (Fin m → Fin n → ZMod p))]
    relabel_uniform eP.symm with v
    simp [eP]
  rw [hmapQ, hmapP]
  refine (PMF.dist_map_le _ _ eP).trans ?_
  rw [← PMF.pi_uniformOfFintype, ← PMF.pi_map (fun _ => PMF.uniformOfFintype (ZMod q))
      (fun _ => ZMod.modulusSwitch p), ← PMF.iid_eq_pi,
    show PMF.uniformOfFintype (Fin (m * n) → ZMod p) = PMF.iid (PMF.uniformOfFintype (ZMod p))
      (m * n) by rw [PMF.iid_eq_pi, PMF.pi_uniformOfFintype]]
  exact (PMF.dist_iid_le _ _ (m * n)).trans
    (mul_le_mul_of_nonneg_left dist_modulusSwitch_uniform_ite_le (Nat.cast_nonneg _))

private theorem advantage_roundedRandom_randomGame_le (p : ℕ) [NeZero p]
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Game.advantage (ModuleLWE.randomGame (roundedDistinguisher p D)) (randomGame p D) ≤
      ((m * n : ℕ) : ℝ≥0) * (if p ∣ q then 0 else (p : ℝ≥0) / q) := by
  rw [show ModuleLWE.randomGame (roundedDistinguisher p D) =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (Fin n → ZMod q))).bind fun A =>
        ((PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).map (roundPolyVec p)).bind fun v =>
          ProbComp.eval (D A v) by
      simp only [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment, roundedDistinguisher,
        PMF.bind_map, Function.comp_def],
    show randomGame p D =
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (Fin n → ZMod q))).bind fun A =>
        (PMF.uniformOfFintype (Fin m → Fin n → ZMod p)).bind fun v => ProbComp.eval (D A v) by
      simp only [randomGame, ProbComp.eval_bind, ProbComp.eval_uniform]]
  refine Game.advantage_bind_le_nnreal _ _ _ fun A =>
    Game.advantage_bind_le_of_closeTo (closeTo_of_dist_le ?_) fun v => ProbComp.eval (D A v)
  have hdist := dist_map_roundPolyVec_le (m := m) (n := n) (q := q) p
  split_ifs at hdist ⊢ <;> simpa using hdist

private theorem succProbability_border_single_le {p B : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
        PMF.pure (lwrIsBorderBool q p B x.val)) true ≤ ((2 * B * p : ℕ) : ℝ≥0∞) / q := by
  let := Classical.decPred (IsRoundingBorder q p B)
  rw [PMF.bind_apply, tsum_fintype,
    show ∑ x : ZMod q, PMF.uniformOfFintype (ZMod q) x *
        PMF.pure (lwrIsBorderBool q p B x.val) true =
      (((Finset.univ : Finset (ZMod q)).filter
        (IsRoundingBorder q p B)).card : ℝ≥0∞) / q by
      rw [Finset.card_filter, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [PMF.uniformOfFintype_apply, ZMod.card, PMF.pure_apply]
      by_cases h : IsRoundingBorder q p B x
      · have hb := (lwrIsBorderBool_eq_true_iff hp hpq x).mpr h
        simp only [h, hb, ↓reduceIte, Nat.cast_one, one_mul, mul_one]
      · have hb : lwrIsBorderBool q p B x.val ≠ true :=
          fun ht => h ((lwrIsBorderBool_eq_true_iff hp hpq x).mp ht)
        simp only [h, hb, Bool.true_eq_false, ↓reduceIte, Nat.cast_zero, zero_mul, mul_zero]]
  gcongr
  exact_mod_cast card_isRoundingBorder_le (q := q) (p := p) (B := B) hp hpq

private theorem succProbability_randomGame_border_le {p B : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    Game.succProbability
        (ModuleLWE.randomGame (m := m) (d := d) (n := n) (q := q) (borderDistinguisher p B)) ≤
      ((m * n : ℕ) : ℝ≥0) * ((2 * B * p : ℕ) : ℝ≥0) / q := by
  let U := PMF.uniformOfFintype (Fin (m * n) → ZMod q)
  have hflatU : (PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).map flattenPolyVec = U := by
    dsimp only [U]
    rw [← PMF.map_id (PMF.uniformOfFintype (Fin (m * n) → ZMod q))]
    relabel_uniform ⟨flattenPolyVec, unflattenPolyVec,
      unflattenPolyVec_flattenPolyVec, flattenPolyVec_unflattenPolyVec⟩ with b
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    show ModuleLWE.randomGame (m := m) (d := d) (n := n) (q := q) (borderDistinguisher p B) =
      U.bind fun u => PMF.pure ((List.ofFn fun c => (u c).val).any (lwrIsBorderBool q p B)) by
      rw [ModuleLWE.randomGame, ModuleLWE.eval_randomExperiment]
      simp only [borderDistinguisher, ProbComp.eval_pure, PMF.bind_const, ← hflatU, PMF.bind_map]
      rfl]
  have hunion : (U.bind fun u => PMF.pure ((List.ofFn fun c => (u c).val).any
        (lwrIsBorderBool q p B))) true ≤ ∑ c : Fin (m * n),
      (U.bind fun u => PMF.pure (lwrIsBorderBool q p B (u c).val)) true := by
    simp_rw [PMF.bind_apply, tsum_fintype]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    by_cases h : (List.ofFn fun c => (u c).val).any (lwrIsBorderBool q p B) = true
    · obtain ⟨c, hc⟩ : ∃ c : Fin (m * n), lwrIsBorderBool q p B (u c).val = true := by
        simpa [List.any_eq_true, List.mem_ofFn] using h
      rw [PMF.pure_apply, ite_eq_left h.symm]
      exact le_trans (by simp [PMF.pure_apply, hc])
        (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ c))
    · rw [PMF.pure_apply, ite_eq_right (fun heq => h heq.symm)]
      exact zero_le
  refine hunion.trans ((Finset.sum_le_sum (g := fun _ => ((2 * B * p : ℕ) : ℝ≥0∞) / q)
      fun c _ => ?_).trans ?_)
  · have : U.bind (fun u => PMF.pure (lwrIsBorderBool q p B (u c).val)) =
        (U.map (fun u => u c)).bind (fun x => PMF.pure (lwrIsBorderBool q p B x.val)) := by
      rw [PMF.bind_map]; rfl
    rw [this, show U = PMF.pi fun _ : Fin (m * n) => PMF.uniformOfFintype (ZMod q) from
      PMF.pi_uniformOfFintype.symm, PMF.pi_map_eval]
    exact succProbability_border_single_le hp hpq
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc,
      ENNReal.coe_div (by exact_mod_cast NeZero.ne q)]
    simp

private theorem advantage_realGame_roundedLWE_le {p B : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (secretLaw : PMF (Fin d → Fin n → ZMod q)) (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (hB : ∀ e ∈ errorLaw.support, ModuleSIS.inInfNormBound B e)
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    Game.advantage (realGame p secretLaw D)
        (ModuleLWE.realGame secretLaw errorLaw (roundedDistinguisher p D)) ≤
      Game.succProbability
        (ModuleLWE.realGame secretLaw errorLaw (borderDistinguisher p B)) := by
  let T := (Fin d → Fin n → ZMod q) × (Fin m → Fin n → ZMod q) ×
    Matrix (Fin m) (Fin d) (Fin n → ZMod q)
  let μ : PMF T := secretLaw.bind fun s => errorLaw.bind fun e =>
    (PMF.uniformOfFintype (Matrix (Fin m) (Fin d) (Fin n → ZMod q))).map fun A => (s, e, A)
  let g0 (x : T) : Game := ProbComp.eval (D x.2.2 (sample p x.2.2 x.1))
  let g1 (x : T) : Game :=
    ProbComp.eval (D x.2.2 (roundPolyVec p (ModuleLWE.sample x.2.2 x.1 x.2.1)))
  let gerr (x : T) : Game :=
    ProbComp.eval (borderDistinguisher p B x.2.2 (ModuleLWE.sample x.2.2 x.1 x.2.1))
  have hreal (F : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod q) →
      ProbComp Bool) : ModuleLWE.realGame secretLaw errorLaw F =
      μ.bind fun x => ProbComp.eval (F x.2.2 (ModuleLWE.sample x.2.2 x.1 x.2.1)) := by
    simp only [μ, ModuleLWE.realGame, ModuleLWE.eval_realExperiment, PMF.monad_bind_eq_bind,
      pmf_norm]
  rw [show realGame p secretLaw D = μ.bind g0 by
      simp only [μ, g0, realGame, ProbComp.eval_bind, ProbComp.eval_uniform, pmf_norm,
        PMF.bind_const],
    hreal (roundedDistinguisher p D), hreal (borderDistinguisher p B)]
  have hpt : ∀ x ∈ μ.support,
      g0 x true ≤ g1 x true + gerr x true ∧ g1 x true ≤ g0 x true + gerr x true := by
    rintro ⟨s, e, A⟩ hx
    dsimp only [μ] at hx
    supp_cases hx
    have he : ModuleSIS.inInfNormBound B e := hB e ‹_›
    by_cases hbd : HasBorder q p B (ModuleLWE.sample A s e)
    · rw [show gerr (s, e, A) true = 1 by
        simp only [gerr, borderDistinguisher, ProbComp.eval_pure, PMF.pure_apply,
          (borderDistinguisher_eq_true_iff hp hpq (ModuleLWE.sample A s e)).mpr hbd, ite_true]]
      exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
    · have hsame : roundPolyVec p (ModuleLWE.sample A s e) = sample p A s := by
        funext i j; by_contra hne
        exact hbd ⟨i, j, isRoundingBorder_of_add_modulusSwitch_ne (he i j) hne⟩
      rw [show g1 (s, e, A) = g0 (s, e, A) by simp [g0, g1, hsame]]
      exact ⟨le_self_add, le_self_add⟩
  have hadv := Game.advantage_le_of_apply_le (PMF.apply_ne_top (μ.bind gerr) true)
    (PMF.bind_apply_le_add_on_support μ true fun x hx => (hpt x hx).1)
    (PMF.bind_apply_le_add_on_support μ true fun x hx => (hpt x hx).2)
  exact NNReal.coe_le_coe.mp
    (by simpa only [Game.coe_succProbability, g1, gerr, roundedDistinguisher] using hadv)

/-- **Concrete secret-agnostic Module-LWE → Module-LWR bound** (`[BanerjeePeikertRosen2012]`,
Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13): for any secret law `secretLaw`,
`B`-bounded `errorLaw`, `0 < p ≤ q`, and distinguisher `D`, `ModuleLWR.advantage` is bounded by
the rounded and border Module-LWE advantages plus border and uniformity errors. -/
theorem advantage_le_moduleLWE {p B : ℕ} [NeZero p] (hpq : p ≤ q)
    (secretLaw : PMF (Fin d → Fin n → ZMod q)) (errorLaw : PMF (Fin m → Fin n → ZMod q))
    (hB : ∀ e ∈ errorLaw.support, ModuleSIS.inInfNormBound B e)
    (D : Matrix (Fin m) (Fin d) (Fin n → ZMod q) → (Fin m → Fin n → ZMod p) → ProbComp Bool) :
    advantage p secretLaw D ≤
      ModuleLWE.advantage secretLaw errorLaw (roundedDistinguisher p D) +
      ModuleLWE.advantage secretLaw errorLaw (borderDistinguisher p B) +
      ((m * n : ℕ) : ℝ≥0) * ((2 * B * p : ℕ) : ℝ≥0) / q +
      ((m * n : ℕ) : ℝ≥0) * (if p ∣ q then 0 else (p : ℝ≥0) / q) := by
  have hp : 0 < p := NeZero.pos p
  let gLWE := ModuleLWE.realGame secretLaw errorLaw (roundedDistinguisher p D)
  let gRnd := ModuleLWE.randomGame (roundedDistinguisher p D)
  let gBdReal := ModuleLWE.realGame secretLaw errorLaw (borderDistinguisher p B)
  let gBdRnd := ModuleLWE.randomGame (m := m) (d := d) (n := n) (q := q)
    (borderDistinguisher p B)
  have hbd : Game.succProbability gBdReal ≤
      ModuleLWE.advantage secretLaw errorLaw (borderDistinguisher p B) +
        Game.succProbability gBdRnd := by
    rw [← NNReal.coe_le_coe]
    simpa [ModuleLWE.advantage, gBdReal, gBdRnd] using
      (abs_sub_le_iff.mp (Game.coe_advantage gBdReal gBdRnd).symm.le).1
  dsimp only [advantage]
  game_trans [gLWE, gRnd]
  · exact (advantage_realGame_roundedLWE_le hp hpq secretLaw errorLaw hB D).trans
      (hbd.trans (add_le_add le_rfl
        (succProbability_randomGame_border_le (m := m) (d := d) (n := n) (q := q) hp hpq)))
  · exact le_rfl
  · exact advantage_roundedRandom_randomGame_le p D
  · exact le_of_eq (by dsimp only [ModuleLWE.advantage, gLWE, gRnd]; ring)

end FixedInstance

section Asymptotic

private def roundSampleWord (q p : ℕ) (sample : List Bool) : List Bool :=
  let pair := ModuleLWE.sampleDecoder.decode sample
  encProd encBits (encList encNat)
    (pair.1, pair.2.map fun x : ℕ => ZMod.modulusSwitchResidue q p (x : ℤ))

private def borderSampleWord (q p B : ℕ) (sample : List Bool) : Bool :=
  (ModuleLWE.sampleDecoder.decode sample).2.any (lwrIsBorderBool q p B)

private theorem roundSampleWord_encodeSample {m d n q p : ℕ} (hq : 0 < q) (hp : 0 < p)
    (A : Matrix (Fin m) (Fin d) (Fin n → ZMod q)) (b : Fin m → Fin n → ZMod q) :
    roundSampleWord q p (ModuleLWE.encodeSample (A, b)) =
      encodeSample (A, roundPolyVec p b) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [roundSampleWord, encodeSample, ModuleLWE.encodeSample, Decoder.decode_enc]
  dsimp only
  congr 2
  rw [List.map_ofFn, List.ofFn_inj]
  funext c
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective c
  simp [flattenPolyVec_apply, roundPolyVec, ZMod.modulusSwitchResidue_eq_val hq hp]

/-- Binary polynomial-time input-rounding preparation mapping `ModuleLWE.Input` to
`ModuleLWR.Input`. -/
theorem computableInPolyTime_roundInput {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat) :
    ComputableInPolyTime
      (fun x : ModuleLWE.Input m d n q =>
        (⟨x.secParam, x.matrix, roundPolyVec (p x.secParam) x.target⟩ : Input m d n q p))
      (ModuleLWE.encInput m d n q) (encInput m d n q p) := by
  have hκ := ModuleLWE.Input.computableInPolyTime_secParam
    (ComputableInPolyTime.id' (encIn := ModuleLWE.encInput m d n q))
  have hpair := ModuleLWE.Input.computableInPolyTime_sampleDecoded
    (ComputableInPolyTime.id' (encIn := ModuleLWE.encInput m d n q))
  have hround : ComputableInPolyTime (fun x : ModuleLWE.Input m d n q =>
      roundSampleWord (q x.secParam) (p x.secParam) (ModuleLWE.encodeSample (x.matrix, x.target)))
      (ModuleLWE.encInput m d n q) encBits := by
    have _ := hq.comp hκ
    have _ := hp.comp hκ
    have _ := hpair
    realize_ppt [roundSampleWord]
  have hprep : ComputableInPolyTime (fun x : ModuleLWE.Input m d n q =>
      (x.secParam, roundSampleWord (q x.secParam) (p x.secParam)
        (ModuleLWE.encodeSample (x.matrix, x.target))))
      (ModuleLWE.encInput m d n q) (encProd encUnary encBits) := hκ.prod hround
  refine ComputableInPolyTime.of_enc_eq hprep fun x => ?_
  simp only [encInput, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk]
  congr 1
  simp only [Input.words, Prod.mk.injEq, true_and]
  exact (roundSampleWord_encodeSample (NeZero.pos (q x.secParam))
    (NeZero.pos (p x.secParam)) x.matrix x.target).symm

/-- `roundedDistinguisher` preserves uniform strict PPT. -/
theorem isPPT_roundedDistinguisher {m d n q p : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    {D : Distinguisher m d n q p} (hD : D.IsPPT) :
    ModuleLWE.Distinguisher.IsPPT (fun κ => roundedDistinguisher (p κ) (D κ)) :=
  IsPPTOn.preprocess hD (computableInPolyTime_roundInput hq hp)

/-- `borderDistinguisher` is uniform strict PPT when `q, p, B` are binary polynomial-time. -/
theorem isPPT_borderDistinguisher {m d n q p B : ℕ → ℕ} [∀ κ, NeZero (q κ)]
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat) :
    ModuleLWE.Distinguisher.IsPPT (m := m) (d := d) (n := n) (q := q)
      (fun κ => borderDistinguisher (p κ) (B κ)) := by
  have hκ := ModuleLWE.Input.computableInPolyTime_secParam
    (ComputableInPolyTime.id' (encIn := ModuleLWE.encInput m d n q))
  have hpair := ModuleLWE.Input.computableInPolyTime_sampleDecoded
    (ComputableInPolyTime.id' (encIn := ModuleLWE.encInput m d n q))
  have hword : ComputableInPolyTime (fun x : ModuleLWE.Input m d n q =>
      borderSampleWord (q x.secParam) (p x.secParam) (B x.secParam)
        (ModuleLWE.encodeSample (x.matrix, x.target)))
      (ModuleLWE.encInput m d n q) encBool := by
    have _ := hq.comp hκ
    have _ := hp.comp hκ
    have _ := hB.comp hκ
    have _ := hpair.snd'
    realize_ppt [borderSampleWord]
  refine hword.isPPTOn.congr fun x => ?_
  simp only [borderDistinguisher, borderSampleWord, ModuleLWE.encodeSample, Decoder.decode_enc]

end Asymptotic

end ModuleLWR

/-- **Asymptotic secret-agnostic Module-LWE → Module-LWR reduction** (`[BanerjeePeikertRosen2012]`,
Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13): `DecisionModuleLWEWith` with
`B`-bounded errors implies `DecisionModuleLWRWith` for the same secret law whenever `p ≤ q`,
`m * n * B * p / q` and `(if p ∣ q then 0 else m * n * p / q)` are negligible, and `q, p, B`
are binary polynomial-time. -/
theorem decisionModuleLWRWith_of_decisionModuleLWEWith {m d n q p B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)]
    {secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ))}
    {error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))}
    (hlwe : DecisionModuleLWEWith m d n q secret error) (hpq : ∀ κ, p κ ≤ q κ)
    (hbound : ∀ κ, ∀ e ∈ (error κ).support, ModuleSIS.inInfNormBound (B κ) e)
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat)
    (hborder : Negligible fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ)
    (hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) :
    DecisionModuleLWRWith m d n q p secret := by
  intro D hD
  have h1 : Negligible fun κ =>
      ModuleLWE.advantage (secret κ) (error κ) (ModuleLWR.roundedDistinguisher (p κ) (D κ)) :=
    hlwe _ (ModuleLWR.isPPT_roundedDistinguisher hq hp hD)
  have h2 : Negligible fun κ =>
      ModuleLWE.advantage (secret κ) (error κ) (ModuleLWR.borderDistinguisher (p κ) (B κ)) :=
    hlwe _ (ModuleLWR.isPPT_borderDistinguisher (m := m) (d := d) (n := n) hq hp hB)
  have hborder' : Negligible fun κ =>
      (↑(m κ * n κ * (B κ * p κ)) : ℝ≥0) * (↑(q κ) : ℝ≥0)⁻¹ :=
    hborder.congr fun κ => by push_cast; ring
  have hle : ∀ κ, ModuleLWR.advantage (p κ) (secret κ) (D κ) ≤
      ModuleLWE.advantage (secret κ) (error κ) (ModuleLWR.roundedDistinguisher (p κ) (D κ)) +
      ModuleLWE.advantage (secret κ) (error κ) (ModuleLWR.borderDistinguisher (p κ) (B κ)) +
      (2 : ℝ≥0) * ((↑(m κ * n κ * (B κ * p κ)) : ℝ≥0) * (↑(q κ) : ℝ≥0)⁻¹) +
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ) := fun κ =>
    (ModuleLWR.advantage_le_moduleLWE (hpq κ) (secret κ) (error κ) (hbound κ) (D κ)).trans_eq
      (by push_cast; ring)
  negligible using hle

/-- **Uniform-secret Module-LWE → Module-LWR reduction** (`[BanerjeePeikertRosen2012]`,
Section 3.1, Theorem 3.2, printed pp. 12–13 / PDF pp. 12–13): `DecisionModuleLWE` with
`B`-bounded polynomial noise implies `DecisionModuleLWR`. -/
theorem decisionModuleLWR_of_decisionModuleLWE {m d n q p B : ℕ → ℕ}
    [∀ κ, NeZero (q κ)] [∀ κ, NeZero (p κ)] {noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ))}
    (hlwe : DecisionModuleLWE m d n q noise) (hpq : ∀ κ, p κ ≤ q κ)
    (hbound : ∀ κ, ∀ e ∈ (noise κ).support, ∀ j, |(e j).valMinAbs| ≤ B κ)
    (hq : ComputableInPolyTime q encUnary encNat) (hp : ComputableInPolyTime p encUnary encNat)
    (hB : ComputableInPolyTime B encUnary encNat)
    (hborder : Negligible fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ)
    (hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) :
    DecisionModuleLWR m d n q p :=
  decisionModuleLWRWith_of_decisionModuleLWEWith hlwe hpq
    (fun κ _ he i j => hbound κ _ ((PMF.mem_support_pi_iff _ _).mp he i) j)
    hq hp hB hborder hunif

end Cslib.Crypto
