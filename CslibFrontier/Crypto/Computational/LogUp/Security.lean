/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.IP
public import CslibFrontier.Computability.Interactive.Basic
public import CslibFrontier.Computability.Interactive.Security
public import CslibFrontier.Crypto.Computational.LogUp.Scheme
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Crypto.Protocols.LogUp
public import CslibFrontier.Foundations.Control.Monad.Memoize
import CslibFrontier.Computability.Interactive.Plain
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Soundness, completeness, IP membership, and Fiat–Shamir ROM security for grand products and LogUp

This module builds on `Cslib.Crypto.Protocols.LogUp` and
`CslibFrontier.Crypto.Computational.LogUp.Scheme` to prove end-to-end interactive and
non-interactive security properties:

1. **Plain-model interactive reductions (`grandProdReduction_complete`,
   `grandProdReduction_sound_of_ne`, `logUpReduction_complete`,
   `logUpReduction_sound_of_invalid`):** exact `= 1` completeness and Schwartz–Zippel soundness
   `max a.length b.length / |F|` for the Bayer–Groth grand-product reduction, plus pole-avoidance
   completeness (`≥ 1 - |t.toFinset| / q`) and unconditional soundness
   `((|f.toFinset ∪ t.toFinset| - 1) / q)` for Haböck's LogUp reduction over prime fields
   `ZMod q`.
2. **Word-level statistical completeness/soundness, asymptotic `Negligible` soundness, and `IP`
   membership (`grandProdWordVerifier_complete`, `grandProdWordVerifier_sound`,
   `grandProdWordVerifier_negligible_sound`, `grandProd_mem_IP`, `logUpWordVerifier_complete`,
   `logUpWordVerifier_sound`, `logUpWordVerifier_negligible_sound`, `logUp_mem_IP`):** proves
   completeness and unconditional statistical soundness against all stateful randomized word
   provers `Cslib.Complexity.Prover Unit`, asymptotic negligible soundness bounds, and `IP`
   membership on prime-modulus promise domains guarded by `4 * max |left| |right| ≤ q` and
   `4 * (|witness| + |table|) ≤ q`.
3. **Fiat–Shamir random-oracle completeness and adaptive soundness (`fsGrandProd_complete_rom`,
   `fsGrandProd_sound_rom_le`, `fsLogUp_complete_rom`, `fsLogUp_sound_rom_le`):** in the lazy
   list-memoized random-oracle model, `Q`-query adaptive probabilistic provers fail soundness with
   probability at most `(Q + 1) * (D / q)` (grand product) and `(Q + 1) * ((S - 1) / q)` (LogUp).
4. **Negative refutation (`grandProdWordVerifier_le_one_rejects`):** proves that `q ≤ 1` is
   deterministically rejected with acceptance probability `0`. Concrete boundary counterexamples
   live in `CslibFrontierTests.Crypto.LogUpSecurity`.

## Main definitions

* `Cslib.Crypto.LogUp.grandProdIPVerifier`, `Cslib.Crypto.LogUp.logUpIPVerifier`:
  guarded strict oracle-PPT verifiers for `IP` membership on prime-modulus promise domains.
* `Cslib.Crypto.LogUp.fsGrandProdVerifyROM`, `Cslib.Crypto.LogUp.fsGrandProdGame`:
  lazy-ROM Fiat–Shamir grand-product verifier and adaptive soundness experiment.
* `Cslib.Crypto.LogUp.fsLogUpVerifyROM`, `Cslib.Crypto.LogUp.fsLogUpProveROM`,
  `Cslib.Crypto.LogUp.fsLogUpGame`: lazy-ROM Fiat–Shamir LogUp prover, verifier, and adaptive
  soundness experiment.

## Main results

* `Cslib.Crypto.LogUp.grandProdReduction_complete`,
  `Cslib.Crypto.LogUp.grandProdReduction_sound_of_ne`,
  `Cslib.Crypto.LogUp.logUpReduction_complete`,
  `Cslib.Crypto.LogUp.logUpReduction_sound_of_invalid`: plain-model completeness and soundness.
* `Cslib.Crypto.LogUp.grandProdWordVerifier_complete`,
  `Cslib.Crypto.LogUp.grandProdWordVerifier_sound`,
  `Cslib.Crypto.LogUp.grandProdWordVerifier_negligible_sound`,
  `Cslib.Crypto.LogUp.grandProd_mem_IP`: word-level grand-product security and `IP` membership.
* `Cslib.Crypto.LogUp.logUpWordVerifier_complete`,
  `Cslib.Crypto.LogUp.logUpWordVerifier_sound`,
  `Cslib.Crypto.LogUp.logUpWordVerifier_negligible_sound`,
  `Cslib.Crypto.LogUp.logUp_mem_IP`: word-level LogUp security and `IP` membership.
* `Cslib.Crypto.LogUp.fsGrandProd_complete_rom`, `Cslib.Crypto.LogUp.fsGrandProd_sound_rom_le`,
  `Cslib.Crypto.LogUp.fsLogUp_complete_rom`, `Cslib.Crypto.LogUp.fsLogUp_sound_rom_le`:
  completeness and adaptive `Q`-query ROM Fiat–Shamir soundness.
* `Cslib.Crypto.LogUp.grandProdWordVerifier_le_one_rejects`: deterministic rejection for `q ≤ 1`.
-/

public section

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Crypto.Protocols.LogUp Cslib.Interactive
  Cslib.ProbComp Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal

namespace Cslib.Crypto.LogUp

/-! ### Shared probability, sampling, and random-oracle helpers -/

private theorem sampleModNat_zmod_outerMeasure_le (width q : ℕ) [NeZero q] (S : Set (ZMod q)) :
    ((ProbComp.eval (sampleModNat width q)).map (Nat.cast : ℕ → ZMod q)).toOuterMeasure S ≤
      (PMF.uniformOfFintype (ZMod q)).toOuterMeasure S + (q : ℝ≥0∞) / 2 ^ width :=
  (closeTo_uniform_sampleModNat width q).symm S

private theorem acceptProb_sampleModNat_le (width q : ℕ) [NeZero q]
    (check : ℕ → Bool) (P : Complexity.Prover Unit) (S : Set (ZMod q))
    (hcheck : ∀ γ : ℕ, check γ = true → (γ : ZMod q) ∈ S) :
    acceptProb (do
      let γ ← ProbOracleComp.sample (sampleModNat width q)
      let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat γ)
      return check γ) P ≤
      (PMF.uniformOfFintype (ZMod q)).toOuterMeasure S + (q : ℝ≥0∞) / 2 ^ width := by
  rw [acceptProb_sample_bind]
  have hle : ∑' γ : ℕ, (ProbComp.eval (sampleModNat width q)) γ *
      acceptProb (do
        let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat γ)
        return check γ) P ≤
      ((ProbComp.eval (sampleModNat width q)).map (Nat.cast : ℕ → ZMod q)).toOuterMeasure S := by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun γ => ?_
    by_cases hmem : (γ : ZMod q) ∈ S
    · simp only [Set.mem_preimage, hmem, Set.indicator_of_mem]
      exact mul_le_of_le_one_right zero_le (_root_.PMF.coe_le_one _ true)
    · have hc : check γ = false := Bool.eq_false_iff.mpr fun h => hmem (hcheck γ h)
      have hz : acceptProb (do
          let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat γ)
          return check γ) P = 0 := by
        rw [hc]
        refine acceptProb_eq_zero P fun x hx => ?_
        simp only [Prover.run_bind, Prover.run_pure, Prover.run_map, Prover.run_query] at hx
        supp_cases hx
        rfl
      rw [hz, mul_zero]
      exact zero_le
  exact hle.trans (sampleModNat_zmod_outerMeasure_le width q S)

private theorem uniform_pole_avoidance_compl_le (q : ℕ) [NeZero q] (t : List (ZMod q)) :
    (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {β : ZMod q | ∀ y ∈ t, β + y ≠ 0}ᶜ ≤
      (t.toFinset.card : ℝ≥0∞) / q := by
  classical
  let badFin : Finset (ZMod q) := t.toFinset.image (-·)
  have hsub : {β : ZMod q | ∀ y ∈ t, β + y ≠ 0}ᶜ ⊆ (badFin : Set (ZMod q)) := by
    intro β hβ
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Classical.not_not] at hβ
    obtain ⟨y, hy, hy0⟩ := hβ
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨y, List.mem_toFinset.mpr hy, (eq_neg_iff_add_eq_zero.mpr hy0).symm⟩)
  have hle : (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {β : ZMod q | ∀ y ∈ t, β + y ≠ 0}ᶜ ≤
      (PMF.uniformOfFintype (ZMod q)).toOuterMeasure (badFin : Set (ZMod q)) :=
    MeasureTheory.OuterMeasure.mono _ hsub
  refine hle.trans ?_
  rw [Probability.PMF.toOuterMeasure_uniformOfFintype (badFin : Set (ZMod q))]
  simp only [Finset.mem_coe, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ZMod.card q, ← div_eq_mul_inv]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr Finset.card_image_le) (q : ℝ≥0∞)

private theorem rom_query_game_sound_le {Query : Type} [BEq Query] [LawfulBEq Query]
    (q : ℕ) [NeZero q] (ε : ℝ≥0∞)
    (P : ProbOracleComp (fun _ : Query => ZMod q) Query) {Q : ℕ} (hQ : P.IsQueryBounded Q)
    (cond : Query → Prop) (condb : Query → Bool) (hcond : ∀ k, condb k = true → cond k)
    (check : Query → ZMod q → Bool)
    (bad : List (Query × ZMod q) → Prop)
    (hbase : ¬ bad [])
    (hstep : ∀ query cache, ¬ bad cache →
      (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {v | bad ((query, v) :: cache)} ≤ ε)
    (hwin : ∀ query v cache', cond query → check query v = true → (query, v) ∈ cache' →
      bad cache') :
    (ProbOracleComp.runWith (memoize fun _ : Query => PMF.uniformOfFintype (ZMod q))
      (do
        let key ← P
        let v ← ProbOracleComp.query key
        return condb key && check key v) []).toOuterMeasure {r | r.1 = true} ≤
      (Q + 1 : ℝ≥0∞) * ε := by
  let prog : ProbOracleComp (fun _ : Query => ZMod q) Bool := do
    let key ← P
    let v ← ProbOracleComp.query key
    return condb key && check key v
  let μ := ProbOracleComp.runWith (memoize fun _ : Query => PMF.uniformOfFintype (ZMod q)) prog []
  have hQ_game : prog.IsQueryBounded (Q + 1) :=
    hQ.bind_on_support fun key _ =>
      (OracleComp.IsCostBounded.query (spec := _)
        (cost := Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.inr key)).bind fun _ => .pure _ 0
  have hle_bad : μ.toOuterMeasure {r | r.1 = true} ≤ μ.toOuterMeasure {r | bad r.2} := by
    refine μ.toOuterMeasure_mono fun ⟨ok, cache'⟩ ⟨htrue, hmem⟩ => ?_
    simp only [μ, prog, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure] at hmem
    supp_cases hmem with ⟨⟨key, c1⟩, _, ⟨v, c2⟩, hqm, rfl, rfl⟩
    have hkv : (key, v) ∈ cache' := by
      rcases (RandomOracle.mem_support_memoize_iff _ key c1 (v, cache')).mp hqm with
        ⟨hlookup, hnext⟩ | ⟨_, _, hnext⟩
      · dsimp only at hlookup hnext
        rw [hnext]
        obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp hlookup
        simp [hlist]
      · dsimp only at hnext
        rw [hnext]
        exact List.mem_cons_self
    simp only [Set.mem_ofPred_eq, Bool.and_eq_true] at htrue
    exact hwin key v cache' (hcond key htrue.1) htrue.2 hkv
  have hmem_step : ∀ query cache, ¬ bad cache →
      (memoize (fun _ : Query => PMF.uniformOfFintype (ZMod q)) query cache).toOuterMeasure
        {x | bad x.2} ≤ ((fun _ : Query => 1) query : ℕ) * ε := by
    intro query cache hgood
    simp only [Nat.cast_one, one_mul]
    cases hlu : cache.lookup query with
    | some v =>
      rw [memoize_of_some _ _ _ _ hlu]
      simp [PMF.monad_pure_eq_pure, PMF.toOuterMeasure_pure_apply, hgood]
    | none =>
      rw [memoize_of_none _ _ _ hlu]
      simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
      refine (le_of_eq ?_).trans (hstep query cache hgood)
      rw [PMF.toOuterMeasure_apply]
      refine tsum_congr fun v => ?_
      by_cases hv : bad ((query, v) :: cache) <;> simp [hv]
  have hbound := ProbOracleComp.toOuterMeasure_bad_le (bad := bad)
    (fun _ => 1) (fun _ => ε) 0 hmem_step (fun _ _ _ _ _ _ => by simp) hQ_game hQ_game hbase
  simpa only [Nat.cast_add, Nat.cast_one, mul_zero, add_zero] using hle_bad.trans hbound

private theorem logUpMultsWord_getD_eq {q : ℕ} (hp : Nat.Prime q) {f t : List ℕ}
    (j : Fin (t.map (Nat.cast : ℕ → ZMod q)).length) :
    (logUpMultsWord q f t).getD j.val 0 =
      (f.map (Nat.cast : ℕ → ZMod q)).count (t.map (Nat.cast : ℕ → ZMod q))[j] := by
  have hlen : (logUpMultsWord q f t).length = t.length := logUpMultsWord_length hp.pos f t
  have hlt : j.val < t.length := by simpa using j.isLt
  rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hlt)]
  simp only [logUpMultsWord, hp.ne_zero, ↓reduceIte, Fin.getElem_fin, List.getElem_map,
    List.count_eq_countP, List.countP_map]
  refine congrArg (List.countP · f) (funext fun z => Bool.eq_iff_iff.mpr ?_)
  simpa [Function.comp_def, beq_iff_eq] using (ZMod.natCast_eq_natCast_iff' z t[j.val] q).symm

private theorem ennreal_cast_sub_one (n : ℕ) :
    ((n - 1 : ℕ) : ℝ≥0∞) = (n : ℝ≥0∞) - 1 := by
  cases n <;> simp

private theorem ennreal_sum_div_toNNReal_le {x : ℝ≥0∞} {a q w : ℕ} (hq : q ≠ 0)
    (hx : x ≤ (a : ℝ≥0∞) / q + (q : ℝ≥0∞) / 2 ^ w) :
    x.toNNReal ≤ (a : ℝ≥0) * (1 / (q : ℝ≥0)) + (q : ℝ≥0) / 2 ^ w := by
  have : NeZero q := ⟨hq⟩
  rw [mul_one_div]
  ennreal_to_nnreal using hx

private theorem logUp_honest_mults_spec {q : ℕ} {f t : List (ZMod q)} (hf : f.length < q) :
    let m := t.map (fun y => f.count y)
    m.length = t.length ∧ (∀ j : Fin t.length, m.getD j.val 0 < q) ∧
      (∀ j : Fin t.length, m.getD j.val 0 = f.count t[j]) := by
  intro m
  refine ⟨List.length_map _, fun j => ?_, fun j => ?_⟩
  · rw [List.getD_eq_getElem _ _ ((List.length_map _).symm ▸ j.isLt)]
    simpa [m] using List.count_le_length.trans_lt hf
  · rw [List.getD_eq_getElem _ _ ((List.length_map _).symm ▸ j.isLt)]
    simp [m]

private theorem zmod_div_two_pow_defaultCoinWidth_le (q : ℕ) :
    (q : ℝ≥0∞) / 2 ^ defaultCoinWidth q ≤ (2 : ℝ≥0∞)⁻¹ ^ 64 := by
  have hpow : q < 2 ^ q.size := Nat.lt_size_self q
  have hpow2 : q * 2 ^ 64 ≤ 2 ^ defaultCoinWidth q := by
    unfold defaultCoinWidth
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ hpow.le).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ENNReal.div_le_of_le_mul ?_
  calc (q : ℝ≥0∞) ≤ ((q * 2 ^ 64 : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 64) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← mul_pow,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, mul_one]
    _ ≤ ((2 ^ defaultCoinWidth q : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 64) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hpow2) zero_le
    _ = ((2 : ℝ≥0∞)⁻¹ ^ 64) * 2 ^ defaultCoinWidth q := by
        rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm]

private theorem nat_div_le_one_div_four {a q : ℕ} (hq : 0 < q) (h : 4 * a ≤ q) :
    (a : ℝ≥0∞) / q ≤ 1 / 4 := by
  have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  calc (a : ℝ≥0∞) / q
    _ = (4 : ℝ≥0∞)⁻¹ * ((4 * a : ℕ) : ℝ≥0∞) / q := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ (4 : ℝ≥0∞)⁻¹ * q / q :=
        ENNReal.div_le_div_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) zero_le) _
    _ = (4 : ℝ≥0∞)⁻¹ * (q / q) := mul_div_assoc _ _ _
    _ = 1 / 4 := by
          rw [ENNReal.div_self hq0 (ENNReal.natCast_ne_top _), mul_one, one_div]

private theorem one_fourth_add_inv_pow_64_le_one_third :
    (1 / 4 : ℝ≥0∞) + (2 : ℝ≥0∞)⁻¹ ^ 64 ≤ 1 / 3 := by
  have h : (1 / 4 : ℝ) + (2 : ℝ)⁻¹ ^ 64 ≤ 1 / 3 := by norm_num
  have hnn : (1 / 4 : ℝ≥0) + (2 : ℝ≥0)⁻¹ ^ 64 ≤ 1 / 3 := by exact_mod_cast h
  simpa only [ENNReal.coe_add, ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0),
    ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0), ENNReal.coe_pow,
    ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat] using
    ENNReal.coe_le_coe.mpr hnn

private theorem logUpVerifyCond_honest {q : ℕ} [Fact (Nat.Prime q)] {f t : List (ZMod q)}
    (hnodup : t.Nodup) (hf : f.length < q) (hsub : ∀ x ∈ f, x ∈ t) {β : ZMod q}
    (htβ : ∀ y ∈ t, β + y ≠ 0) :
    logUpVerifyCond q f t (t.map (fun y => f.count y)) β := by
  obtain ⟨hm_len, hm_lt, hm_eq⟩ := logUp_honest_mults_spec hf
  exact ⟨hnodup, hf, hm_len, hm_lt, fun x hx => htβ x (hsub x hx), htβ,
    logUp_complete_eval hnodup hsub hm_eq β⟩

private theorem grandProdReduction_outputOn (F : Type) [CommRing F] [Fintype F] [DecidableEq F]
    (ab : List F × List F) (τ : Spec.Transcript (grandProdSpec F)) :
    (grandProdReduction F).verifier.outputOn ab τ =
      if (ab.1.map (τ.1 + ·)).prod = (ab.2.map (τ.1 + ·)).prod then some () else none := by
  simp only [Verifier.outputOn, grandProdReduction, grandProdSpec, Spec.Transcript.challenges,
    OracleComp.interpret_pure]
  rfl

private theorem logUpReduction_outputOn (q : ℕ) [Fact (Nat.Prime q)]
    (ft : List (ZMod q) × List (ZMod q)) (τ : Spec.Transcript (logUpSpec q)) :
    (logUpReduction q).verifier.outputOn ft τ =
      open Classical in if logUpVerifyCond q ft.1 ft.2 τ.1 τ.2.1 then some () else none := by
  have h : (logUpReduction q).verifier.outputOn ft τ =
      open Classical in
      if decide (logUpVerifyCond q ft.1 ft.2 τ.1 τ.2.1) then some () else none := rfl
  rw [h]
  classical
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (of_decide_eq_true h1) h2
  · exact absurd (decide_eq_true h3) h1
  · rfl

/-! ### Plain-model interactive completeness and soundness -/

/-- The plain-model Bayer–Groth grand-product reduction is perfectly complete for multiset
equality over any finite commutative ring `F`. -/
theorem grandProdReduction_complete (F : Type) [CommRing F] [Fintype F] [DecidableEq F] :
    (grandProdReduction F).Complete World.plain
      (fun ab _ => Multiset.ofList ab.1 = Multiset.ofList ab.2) Accept 0 := by
  intro ab _ hab
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [grandProdReduction_outputOn]
  simp only [grandProdReduction, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
    PMF.pure_bind, PMF.toOuterMeasure_bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun γ => le_of_eq ?_
  have hprod : (ab.1.map fun x : F => γ + x).prod = (ab.2.map fun x : F => γ + x).prod := by
    have hm : Multiset.ofList (ab.1.map fun x : F => γ + x) =
        Multiset.ofList (ab.2.map fun x : F => γ + x) := by
      simpa only [Multiset.map_coe] using congrArg (Multiset.map (γ + ·)) hab
    rw [← Multiset.prod_coe, hm, Multiset.prod_coe]
  refine (PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ⟨?_, trivial⟩)
  simp [hprod]

/-- Unconditional per-instance soundness of `grandProdReduction F`: on any distinct multisets over
a finite integral domain `F`, every prover strategy is accepted with probability at most
`max ab.1.length ab.2.length / Fintype.card F`. -/
theorem grandProdReduction_sound_of_ne (F : Type) [CommRing F] [IsDomain F] [Fintype F]
    [DecidableEq F] {ab : List F × List F} (hne : Multiset.ofList ab.1 ≠ Multiset.ofList ab.2)
    {α : Type} (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (grandProdSpec F) α)) :
    (World.plain.eval ((grandProdReduction F).verifier.execute ab P)).toOuterMeasure
        {r | r.output.isSome} ≤
      (max ab.1.length ab.2.length : ℝ≥0∞) / Fintype.card F := by
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [grandProdReduction_outputOn]
  simp only [grandProdReduction, runStrategy, plainLaw_bind, plainLaw_sample, plainLaw_pure,
    PMF.pure_bind, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply,
    grandProdSpec]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun strat => ?_
  rw [ProbComp.eval_uniform]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  refine le_trans (tsum_le_tsum
    (g := {γ : F | (ab.1.map (γ + ·)).prod = (ab.2.map (γ + ·)).prod}.indicator
      (PMF.uniformOfFintype F)) fun γ => ?_) ?_
  · have h1 : ∑' a_1 : ProverStrategy (ProbOracleComp OracleSpec.empty) [] α,
        (plainLaw (strat γ)) a_1 *
          (if (if (ab.1.map (γ + ·)).prod = (ab.2.map (γ + ·)).prod
              then some () else none : Option Unit).isSome = true then (1 : ℝ≥0∞) else 0) ≤
        if (ab.1.map (γ + ·)).prod = (ab.2.map (γ + ·)).prod then (1 : ℝ≥0∞) else 0 :=
      Probability.PMF.tsum_mul_le_of_forall_le _ fun _ => by
        by_cases h : (ab.1.map (γ + ·)).prod = (ab.2.map (γ + ·)).prod <;> simp [h]
    exact (mul_le_mul_of_nonneg_left h1 zero_le).trans (by
      by_cases h : (ab.1.map (γ + ·)).prod = (ab.2.map (γ + ·)).prod <;> simp [h])
  · rw [← PMF.toOuterMeasure_apply,
      ← (Monotone.map_max (f := (Nat.cast : ℕ → ℝ≥0∞)) fun _ _ => Nat.cast_le.mpr)]
    exact toOuterMeasure_grandProd_eval_eq_le hne

/-- Completeness of `logUpReduction q` over a prime field `ZMod q`: when `t.Nodup`,
`f.length < q`, and `∀ x ∈ f, x ∈ t`, the honest prover is rejected only when `β` hits `-y` for
some `y ∈ t`, giving failure probability at most `t.toFinset.card / q`. -/
theorem logUpReduction_complete (q : ℕ) [Fact (Nat.Prime q)] {f t : List (ZMod q)}
    (hnodup : t.Nodup) (hf : f.length < q) (hsub : ∀ x ∈ f, x ∈ t) :
    (World.plain.eval ((logUpReduction q).run (f, t) ())).toOuterMeasure
        {r | ¬ r.output.isSome} ≤
      (t.toFinset.card : ℝ≥0∞) / q := by
  classical
  rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [logUpReduction_outputOn]
  simp only [logUpReduction, runStrategy, plainLaw_bind, plainLaw_pure,
    plainLaw_sample, PMF.pure_bind, PMF.bind_bind, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_pure_apply, logUpSpec, Set.mem_preimage, Set.mem_ofPred_eq,
    ProbComp.eval_uniform]
  refine (tsum_le_tsum fun β => ?_).trans
    (by rw [← PMF.toOuterMeasure_apply]; exact uniform_pole_avoidance_compl_le q t)
  by_cases htβ : ∀ y ∈ t, β + y ≠ 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (logUpVerifyCond_honest hnodup hf hsub htβ))]
    simp
  · exact (mul_le_of_le_one_right zero_le (by split_ifs <;> simp)).trans
      (le_of_eq (by simp [Set.mem_ofPred_eq, htβ]))

private theorem logUpReduction_sound_prefix {q : ℕ} [Fact (Nat.Prime q)] {f t : List (ZMod q)}
    (hbad : ¬ (t.Nodup ∧ f.length < q ∧ ∀ x ∈ f, x ∈ t)) {α : Type} (m : List ℕ)
    (cont : ZMod q →
      ProbOracleComp OracleSpec.empty (ProverStrategy (ProbOracleComp OracleSpec.empty) [] α))
    (hpre : t.Nodup ∧ f.length < q ∧ m.length = t.length ∧ ∀ j : Fin t.length, m.getD j.val 0 < q) :
    ∑' β : ZMod q, (PMF.uniformOfFintype (ZMod q)) β *
        ∑' a_1 : ProverStrategy (ProbOracleComp OracleSpec.empty) [] α,
          (plainLaw (cont β)) a_1 *
            (if (open Classical in if logUpVerifyCond q f t m β
              then some () else none : Option Unit).isSome = true then (1 : ℝ≥0∞) else 0) ≤
      ((f.toFinset ∪ t.toFinset).card - 1 : ℝ≥0∞) / q := by
  classical
  rcases hpre with ⟨hnodup, hf, _, hm_lt⟩
  have hex : ∃ x ∈ f, x ∉ t := by
    by_contra hno
    push Not at hno
    exact hbad ⟨hnodup, hf, hno⟩
  refine le_trans (tsum_le_tsum
    (g := {β : ZMod q | (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
      logUpWitnessEval f β = logUpTableEval t (fun j => m.getD j.val 0) β}.indicator
      (PMF.uniformOfFintype (ZMod q))) fun β => ?_) ?_
  · by_cases heq : (∀ x ∈ f, β + x ≠ 0) ∧ (∀ y ∈ t, β + y ≠ 0) ∧
        logUpWitnessEval f β = logUpTableEval t (fun j => m.getD j.val 0) β
    · have h1 : ∑' a_1, (plainLaw (cont β)) a_1 *
          (if (if logUpVerifyCond q f t m β
            then some () else none : Option Unit).isSome = true then (1 : ℝ≥0∞) else 0) ≤ 1 :=
        Probability.PMF.tsum_mul_le_of_forall_le _ fun _ => by split_ifs <;> simp
      exact (mul_le_mul_of_nonneg_left h1 zero_le).trans
        (le_of_eq (by rw [mul_one, Set.indicator_of_mem heq]))
    · have hnot : ¬ logUpVerifyCond q f t m β := fun h => heq h.2.2.2.2
      have h0 : ∑' a_1, (plainLaw (cont β)) a_1 *
          (if (if logUpVerifyCond q f t m β
            then some () else none : Option Unit).isSome = true then (1 : ℝ≥0∞) else 0) ≤ 0 :=
        Probability.PMF.tsum_mul_le_of_forall_le _ fun _ => by simp [hnot]
      exact (mul_le_mul_of_nonneg_left h0 zero_le).trans (by simp)
  · rw [← PMF.toOuterMeasure_apply, ← ennreal_cast_sub_one]
    simpa only [ZMod.card q] using toOuterMeasure_logUp_eval_eq_le hnodup hf hm_lt (Or.inl hex)

/-- Unconditional per-instance soundness of `logUpReduction q`: whenever `(f, t)` fails
`t.Nodup ∧ f.length < q ∧ ∀ x ∈ f, x ∈ t`, every adaptive prover strategy is accepted with
probability at most `((f.toFinset ∪ t.toFinset).card - 1) / q`. -/
theorem logUpReduction_sound_of_invalid (q : ℕ) [Fact (Nat.Prime q)]
    {f t : List (ZMod q)} (hbad : ¬ (t.Nodup ∧ f.length < q ∧ ∀ x ∈ f, x ∈ t))
    {α : Type} (P : ProbOracleComp OracleSpec.empty
      (ProverStrategy (ProbOracleComp OracleSpec.empty) (logUpSpec q) α)) :
    (World.plain.eval ((logUpReduction q).verifier.execute (f, t) P)).toOuterMeasure
        {r | r.output.isSome} ≤
      ((f.toFinset ∪ t.toFinset).card - 1 : ℝ≥0∞) / q := by
  classical
  rw [World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
  simp only [logUpReduction_outputOn]
  simp only [logUpReduction, runStrategy, plainLaw_bind, plainLaw_sample,
    plainLaw_pure, PMF.bind_bind, PMF.pure_bind, PMF.toOuterMeasure_bind_apply,
    PMF.toOuterMeasure_pure_apply, logUpSpec]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun strat => ?_
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun ⟨m, cont⟩ => ?_
  dsimp only
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  by_cases hpre : t.Nodup ∧ f.length < q ∧ m.length = t.length ∧
      ∀ j : Fin t.length, m.getD j.val 0 < q
  · rw [ProbComp.eval_uniform]
    exact logUpReduction_sound_prefix hbad m cont hpre
  · refine Probability.PMF.tsum_mul_le_of_forall_le _ fun β =>
      Probability.PMF.tsum_mul_le_of_forall_le _ fun _ => ?_
    have hnot : ¬ logUpVerifyCond q f t m β := fun h => hpre ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    simp [hnot]

/-! ### Word-level completeness, soundness, `Negligible`, and `IP` membership -/

/-- Exact `= 1` completeness of `grandProdWordVerifier` against every prover `P`. -/
theorem grandProdWordVerifier_complete (coinWidth : ℕ) (inst : GrandProdInstance)
    (hvalid : inst.Valid) (P : Complexity.Prover Unit) :
    Complexity.acceptProb (grandProdWordVerifier coinWidth inst) P = 1 := by
  rcases hvalid with ⟨hq, hmult⟩
  have hcheck : ∀ γ : ℕ, grandProdCheckWord inst.modulus γ inst.left inst.right = true := by
    intro γ
    rw [grandProdCheckWord_iff hq]
    have hm : Multiset.ofList (inst.left.map fun x : ℕ => (γ : ZMod inst.modulus) + x) =
        Multiset.ofList (inst.right.map fun x : ℕ => (γ : ZMod inst.modulus) + x) := by
      have hm0 := congrArg (Multiset.map ((γ : ZMod inst.modulus) + ·)) hmult
      simpa only [Multiset.map_coe, List.map_map, Function.comp_def] using hm0
    rw [← Multiset.prod_coe, hm, Multiset.prod_coe]
  rw [grandProdWordVerifier]
  simp only [decide_eq_true hq, ↓reduceIte, acceptProb_sample_bind]
  have heach : ∀ γ : ℕ,
      acceptProb (do
        let _ ← List.take 0 <$> ProbOracleComp.query ((), encNat γ)
        return grandProdCheckWord inst.modulus γ inst.left inst.right) P = 1 := by
    intro γ
    simp only [hcheck γ, acceptProb, Prover.run_bind, Prover.run_map, Prover.run_query,
      Prover.run_pure, _root_.PMF.bind_map, _root_.PMF.map_bind,
      Function.comp_def]
    simp [PMF.bind_const]
  simp only [heach, mul_one]
  exact PMF.tsum_coe _

/-- Unconditional statistical soundness of `grandProdWordVerifier` against all stateful randomized
word provers `Cslib.Complexity.Prover Unit`. -/
theorem grandProdWordVerifier_sound (coinWidth : ℕ) (inst : GrandProdInstance)
    (hp : Nat.Prime inst.modulus) (hbad : ¬ inst.Valid) (P : Complexity.Prover Unit) :
    Complexity.acceptProb (grandProdWordVerifier coinWidth inst) P ≤
      (max inst.left.length inst.right.length : ℝ≥0∞) / inst.modulus +
        (inst.modulus : ℝ≥0∞) / 2 ^ coinWidth := by
  have : Fact inst.modulus.Prime := ⟨hp⟩
  have hne : Multiset.ofList (inst.left.map (Nat.cast : ℕ → ZMod inst.modulus)) ≠
      Multiset.ofList (inst.right.map (Nat.cast : ℕ → ZMod inst.modulus)) :=
    fun heq => hbad ⟨hp.one_lt, heq⟩
  rw [grandProdWordVerifier]
  simp only [decide_eq_true hp.one_lt, ↓reduceIte]
  have hU := toOuterMeasure_grandProd_eval_eq_le hne
  rw [← (Monotone.map_max (f := (Nat.cast : ℕ → ℝ≥0∞)) fun _ _ => Nat.cast_le.mpr)]
  refine (acceptProb_sampleModNat_le coinWidth inst.modulus
    (fun γ => grandProdCheckWord inst.modulus γ inst.left inst.right) P _ fun γ h => ?_).trans
    (by simpa only [List.length_map, ZMod.card inst.modulus] using add_le_add hU le_rfl)
  simpa only [Set.mem_ofPred_eq, List.map_map, Function.comp_def] using
    (grandProdCheckWord_iff hp.one_lt inst.left inst.right).mp h

/-- Asymptotic `Negligible` soundness error of `grandProdWordVerifier` for any family of invalid
prime-modulus instances with polynomially bounded column lengths, whenever `1 / q n` and
`q n / 2 ^ coinWidth n` are negligible. -/
theorem grandProdWordVerifier_negligible_sound
    {coinWidth : ℕ → ℕ} {inst : ℕ → GrandProdInstance}
    (hp : ∀ n, Nat.Prime (inst n).modulus) (hbad : ∀ n, ¬ (inst n).Valid)
    (hlen₁ : PolynomiallyBounded fun n => (inst n).left.length)
    (hlen₂ : PolynomiallyBounded fun n => (inst n).right.length)
    (hq_neg : Negligible fun n => (1 / (inst n).modulus : ℝ≥0))
    (hwidth_neg : Negligible fun n => ((inst n).modulus : ℝ≥0) / 2 ^ coinWidth n)
    (P : ℕ → Complexity.Prover Unit) :
    Negligible fun n =>
      (Complexity.acceptProb (grandProdWordVerifier (coinWidth n) (inst n)) (P n)).toNNReal := by
  have hlen : PolynomiallyBounded fun n => (inst n).left.length + (inst n).right.length :=
    hlen₁.add hlen₂
  have hle : ∀ n,
      (Complexity.acceptProb (grandProdWordVerifier (coinWidth n) (inst n)) (P n)).toNNReal ≤
        ((inst n).left.length + (inst n).right.length : ℕ) * (1 / (inst n).modulus : ℝ≥0) +
          ((inst n).modulus : ℝ≥0) / 2 ^ coinWidth n := by
    intro n
    have hs := grandProdWordVerifier_sound (coinWidth n) (inst n) (hp n) (hbad n) (P n)
    have hmax : max ((inst n).left.length : ℝ≥0∞) (inst n).right.length ≤
        (((inst n).left.length + (inst n).right.length : ℕ) : ℝ≥0∞) := by
      rw [← (Monotone.map_max (f := (Nat.cast : ℕ → ℝ≥0∞)) fun _ _ => Nat.cast_le.mpr)]
      exact_mod_cast max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hs' := hs.trans (add_le_add (ENNReal.div_le_div_right hmax _) le_rfl)
    exact ennreal_sum_div_toNNReal_le (hp n).ne_zero hs'
  negligible using hle

/-- Guarded word-level grand-product verifier for `IP` membership on prime-modulus inputs. -/
@[expose] noncomputable def grandProdIPVerifier (inst : GrandProdInstance) :
    FunctionOracleComp Unit Bool :=
  if decide (4 * max inst.left.length inst.right.length ≤ inst.modulus) then
    grandProdWordVerifier (defaultCoinWidth inst.modulus) inst
  else
    pure false

/-- `grandProdIPVerifier` runs in strict oracle polynomial time on `encGrandProdInstance`. -/
theorem isOraclePPTOn_grandProdIPVerifier :
    IsOraclePPTOn encGrandProdInstance encBool grandProdIPVerifier := by
  unfold grandProdIPVerifier
  exact IsOraclePPTOn.cond (by polytime) isOraclePPTOn_grandProdWordVerifier_default
    ((ComputableInPolyTime.const false).isOraclePPTOn)

/-- Verifying grand-product multiset equality (with `4 * max |left| |right| ≤ q`) belongs to
`Cslib.Complexity.IP` over the prime-modulus promise domain `PrimeGrandProdInstance`. -/
theorem grandProd_mem_IP :
    {a : PrimeGrandProdInstance |
      4 * max a.val.left.length a.val.right.length ≤ a.val.modulus ∧ a.val.Valid} ∈
      IP encPrimeGrandProdInstance := by
  have hV : IsOraclePPTOn encPrimeGrandProdInstance encBool (fun a => grandProdIPVerifier a.val) :=
    isOraclePPTOn_grandProdIPVerifier.preprocess
      (ComputableInPolyTime.of_eq (f := Subtype.val) fun _ => rfl)
  refine mem_IP_of hV ⟨fun a ⟨hm, hvalid⟩ => ?_, fun a hnot P => ?_⟩ le_rfl le_rfl
  · refine ⟨Complexity.Prover.const [], ?_⟩
    have hc := grandProdWordVerifier_complete (defaultCoinWidth a.val.modulus) a.val hvalid
      (Complexity.Prover.const [])
    have h23 : (2 / 3 : ℝ≥0∞) ≤ 1 := ENNReal.div_le_of_le_mul (by norm_num)
    simpa [grandProdIPVerifier, hm] using h23.trans hc.symm.le
  · by_cases hm : 4 * max a.val.left.length a.val.right.length ≤ a.val.modulus
    · have hbad : ¬ a.val.Valid := fun hv => hnot ⟨hm, hv⟩
      have hs := grandProdWordVerifier_sound (defaultCoinWidth a.val.modulus) a.val a.property
        hbad P
      have h1 : max (a.val.left.length : ℝ≥0∞) a.val.right.length / a.val.modulus ≤ 1 / 4 := by
        rw [← (Monotone.map_max (f := (Nat.cast : ℕ → ℝ≥0∞)) fun _ _ => Nat.cast_le.mpr)]
        exact nat_div_le_one_div_four a.property.pos hm
      have h2 := zmod_div_two_pow_defaultCoinWidth_le a.val.modulus
      simpa [grandProdIPVerifier, hm] using
        hs.trans ((add_le_add h1 h2).trans one_fourth_add_inv_pow_64_le_one_third)
    · have hz : acceptProb (grandProdIPVerifier a.val) P = 0 := by
        refine acceptProb_eq_zero P fun x hx => ?_
        simp only [grandProdIPVerifier, decide_eq_false hm, Bool.false_eq_true, ↓reduceIte,
          Prover.run_pure, PMF.mem_support_pure_iff] at hx
        exact (Prod.ext_iff.mp hx).1
      simp [hz]

/-- Statistical completeness of `logUpWordVerifier` with the honest polynomial-time word prover
`logUpHonestWordProver`: failure probability is at most `|tZ.toFinset| / q + q / 2 ^ coinWidth`. -/
theorem logUpWordVerifier_complete (coinWidth : ℕ) (inst : LogUpInstance)
    (hp : Nat.Prime inst.modulus) (hvalid : inst.Valid) :
    1 - (((inst.table.map (Nat.cast : ℕ → ZMod inst.modulus)).toFinset.card : ℝ≥0∞) /
        inst.modulus + (inst.modulus : ℝ≥0∞) / 2 ^ coinWidth) ≤
      Complexity.acceptProb (logUpWordVerifier coinWidth inst) (logUpHonestWordProver inst) := by
  have : Fact inst.modulus.Prime := ⟨hp⟩
  rcases hvalid with ⟨hwf, hsub⟩
  set m := logUpMultsWord inst.modulus inst.witness inst.table
  have hwf_b : logUpWellFormedWord inst = true := (logUpWellFormedWord_iff inst).mpr hwf
  have hlen : m.length = inst.table.length := logUpMultsWord_length hp.pos _ _
  have hlim : (encList encNat m).length ≤ multListLimit inst.modulus inst.table :=
    length_encList_logUpMultsWord_le hwf.2.2 _
  have hadm : logUpMultsAdmissibleWord inst.modulus inst.table m = true := by
    simp only [logUpMultsAdmissibleWord, decide_eq_true hlen, Bool.true_and, List.all_eq_true,
      decide_eq_true_eq]
    exact logUpMultsWord_mem_lt hwf.2.2 _
  have hacc : Complexity.acceptProb (logUpWordVerifier coinWidth inst)
      (logUpHonestWordProver inst) =
      ∑' β : ℕ, (ProbComp.eval (sampleModNat coinWidth inst.modulus)) β *
        if logUpFracCheckWord inst.modulus β inst.witness inst.table m = true then 1 else 0 := by
    simp only [logUpWordVerifier, hwf_b, ↓reduceIte, acceptProb, Prover.run_bind, Prover.run_map,
      Prover.run_query, logUpHonestWordProver, Prover.const, Prover.stateless, StateT.run,
      _root_.PMF.pure_bind, _root_.PMF.bind_map, Function.comp_def, Prod.map_apply, id_eq]
    rw [List.take_of_length_le hlim, decodeMultsWord_encList]
    simp only [hadm, ↓reduceIte]
    change acceptProb _ (Complexity.Prover.const (encNatList m)) = _
    rw [acceptProb_sample_bind]
    refine tsum_congr fun β => congrArg (_ * ·) ?_
    simp only [acceptProb, Prover.run_bind, Prover.run_map, Prover.run_query, Prover.run_pure,
      Prover.const, Prover.stateless, StateT.run, _root_.PMF.bind_map, _root_.PMF.pure_bind,
      Function.comp_def]
    by_cases hb : logUpFracCheckWord inst.modulus β inst.witness inst.table m = true <;> simp [hb]
  rw [hacc]
  let S : Set (ZMod inst.modulus) :=
    {β | ∀ y ∈ inst.table.map (Nat.cast : ℕ → ZMod inst.modulus), β + y ≠ 0}
  refine (Probability.PMF.one_sub_le_toOuterMeasure_of_compl_le _ S
    ((sampleModNat_zmod_outerMeasure_le coinWidth inst.modulus Sᶜ).trans
      (add_le_add (uniform_pole_avoidance_compl_le inst.modulus _) le_rfl))).trans ?_
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun β => ?_
  by_cases hmem : (β : ZMod inst.modulus) ∈ S
  · have hsubZ : ∀ x ∈ inst.witness.map (Nat.cast : ℕ → ZMod inst.modulus),
        x ∈ inst.table.map (Nat.cast : ℕ → ZMod inst.modulus) := fun _ hx => by
      obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
      exact hsub x₀ hx₀
    have hfrac : logUpFracCheckWord inst.modulus β inst.witness inst.table m = true :=
      (logUpFracCheckWord_iff hp hlen).mpr
        ⟨fun x hx => hmem _ (hsub x hx), fun y hy => hmem _ (List.mem_map.mpr ⟨y, hy, rfl⟩),
          logUp_complete_eval hwf.2.1 hsubZ (logUpMultsWord_getD_eq hp) (β : ZMod inst.modulus)⟩
    simp [hmem, hfrac]
  · simp [hmem]

/-- Unconditional statistical soundness of `logUpWordVerifier` against all stateful randomized
word provers `Cslib.Complexity.Prover Unit`. -/
theorem logUpWordVerifier_sound (coinWidth : ℕ) (inst : LogUpInstance)
    (hp : Nat.Prime inst.modulus) (hbad : ¬ inst.Valid) (P : Complexity.Prover Unit) :
    Complexity.acceptProb (logUpWordVerifier coinWidth inst) P ≤
      (((inst.witness.map (Nat.cast : ℕ → ZMod inst.modulus)).toFinset ∪
        (inst.table.map (Nat.cast : ℕ → ZMod inst.modulus)).toFinset).card - 1 : ℝ≥0∞) /
        inst.modulus + (inst.modulus : ℝ≥0∞) / 2 ^ coinWidth := by
  have : Fact inst.modulus.Prime := ⟨hp⟩
  by_cases hwf : inst.WellFormed
  · have hwf_b : logUpWellFormedWord inst = true := (logUpWellFormedWord_iff inst).mpr hwf
    have hex : ∃ x ∈ inst.witness.map (Nat.cast : ℕ → ZMod inst.modulus),
        x ∉ inst.table.map (Nat.cast : ℕ → ZMod inst.modulus) := by
      by_contra hno
      push Not at hno
      exact hbad ⟨hwf, fun x hx => hno (x : ZMod inst.modulus) (List.mem_map.mpr ⟨x, hx, rfl⟩)⟩
    simp only [logUpWordVerifier, hwf_b, ↓reduceIte, acceptProb, Prover.run_bind, Prover.run_map,
      Prover.run_query, _root_.PMF.map_bind, _root_.PMF.bind_apply]
    refine Probability.PMF.tsum_mul_le_of_forall_le _ fun ⟨rawM, s'⟩ => ?_
    set m := decodeMultsWord rawM
    by_cases hadm : logUpMultsAdmissibleWord inst.modulus inst.table m = true
    · simp only [hadm, ↓reduceIte]
      have hm_parts : m.length = inst.table.length ∧ ∀ c ∈ m, c < inst.modulus := by
        simpa [logUpMultsAdmissibleWord, List.all_eq_true] using hadm
      have hm_lt : ∀ j : Fin (inst.table.map (Nat.cast : ℕ → ZMod inst.modulus)).length,
          m.getD j.val 0 < inst.modulus := fun j => by
        have hlt : j.val < m.length := by
          rw [hm_parts.1]
          simpa using j.isLt
        rw [List.getD_eq_getElem _ _ hlt]
        exact hm_parts.2 _ (List.getElem_mem hlt)
      have hU := toOuterMeasure_logUp_eval_eq_le hwf.2.1 (by simpa using hwf.2.2) hm_lt (Or.inl hex)
      rw [ennreal_cast_sub_one] at hU
      refine (acceptProb_sampleModNat_le coinWidth inst.modulus
        (fun β => logUpFracCheckWord inst.modulus β inst.witness inst.table m)
        { P with init := s' } _ fun β h => ?_).trans (add_le_add hU le_rfl)
      have hf := (logUpFracCheckWord_iff hp hm_parts.1).mp h
      refine ⟨fun _ hx => ?_, fun _ hy => ?_, hf.2.2⟩
      · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
        exact hf.1 x₀ hx₀
      · obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
        exact hf.2.1 y₀ hy₀
    · simp [hadm, Prover.run_pure]
  · have hwf_b : logUpWellFormedWord inst = false :=
      Bool.eq_false_iff.mpr fun h => hwf ((logUpWellFormedWord_iff inst).mp h)
    have hz : acceptProb (logUpWordVerifier coinWidth inst) P = 0 :=
      acceptProb_eq_zero P fun _ hx => by
        simp only [logUpWordVerifier, hwf_b, Bool.false_eq_true, ↓reduceIte,
          Prover.run_pure, PMF.mem_support_pure_iff] at hx
        exact hx ▸ rfl
    rw [hz]
    exact zero_le

/-- Asymptotic `Negligible` soundness error of `logUpWordVerifier` for any family of invalid
prime-modulus instances with polynomially bounded witness and table lengths, whenever `1 / q n` and
`q n / 2 ^ coinWidth n` are negligible. -/
theorem logUpWordVerifier_negligible_sound
    {coinWidth : ℕ → ℕ} {inst : ℕ → LogUpInstance}
    (hp : ∀ n, Nat.Prime (inst n).modulus) (hbad : ∀ n, ¬ (inst n).Valid)
    (hlen : PolynomiallyBounded fun n => (inst n).witness.length + (inst n).table.length)
    (hq_neg : Negligible fun n => (1 / (inst n).modulus : ℝ≥0))
    (hwidth_neg : Negligible fun n => ((inst n).modulus : ℝ≥0) / 2 ^ coinWidth n)
    (P : ℕ → Complexity.Prover Unit) :
    Negligible fun n =>
      (Complexity.acceptProb (logUpWordVerifier (coinWidth n) (inst n)) (P n)).toNNReal := by
  have hle : ∀ n,
      (Complexity.acceptProb (logUpWordVerifier (coinWidth n) (inst n)) (P n)).toNNReal ≤
        ((inst n).witness.length + (inst n).table.length : ℕ) * (1 / (inst n).modulus : ℝ≥0) +
          ((inst n).modulus : ℝ≥0) / 2 ^ coinWidth n := by
    intro n
    have hs := logUpWordVerifier_sound (coinWidth n) (inst n) (hp n) (hbad n) (P n)
    have hcard : (((inst n).witness.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset ∪
        ((inst n).table.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset).card ≤
        (inst n).witness.length + (inst n).table.length := by
      calc _ ≤ ((inst n).witness.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset.card +
            ((inst n).table.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset.card :=
          Finset.card_union_le _ _
        _ ≤ (inst n).witness.length + (inst n).table.length :=
          add_le_add ((List.toFinset_card_le _).trans (by simp))
            ((List.toFinset_card_le _).trans (by simp))
    have hle_num : ((((inst n).witness.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset ∪
        ((inst n).table.map (Nat.cast : ℕ → ZMod (inst n).modulus)).toFinset).card : ℝ≥0∞) - 1 ≤
        (((inst n).witness.length + (inst n).table.length : ℕ) : ℝ≥0∞) :=
      tsub_le_self.trans (Nat.cast_le.mpr hcard)
    have hhs : Complexity.acceptProb (logUpWordVerifier (coinWidth n) (inst n)) (P n) ≤
        (((inst n).witness.length + (inst n).table.length : ℕ) : ℝ≥0∞) / (inst n).modulus +
          ((inst n).modulus : ℝ≥0∞) / 2 ^ coinWidth n :=
      hs.trans (add_le_add (ENNReal.div_le_div_right hle_num _) le_rfl)
    exact ennreal_sum_div_toNNReal_le (hp n).ne_zero hhs
  negligible using hle

/-- Guarded word-level LogUp verifier for `IP` membership on prime-modulus inputs. -/
@[expose] noncomputable def logUpIPVerifier (inst : LogUpInstance) :
    FunctionOracleComp Unit Bool :=
  if decide (4 * (inst.witness.length + inst.table.length) ≤ inst.modulus) then
    logUpWordVerifier (defaultCoinWidth inst.modulus) inst
  else
    pure false

/-- `logUpIPVerifier` runs in strict oracle polynomial time on `encLogUpInstance`. -/
theorem isOraclePPTOn_logUpIPVerifier :
    IsOraclePPTOn encLogUpInstance encBool logUpIPVerifier := by
  unfold logUpIPVerifier
  exact IsOraclePPTOn.cond (by polytime) isOraclePPTOn_logUpWordVerifier_default
    ((ComputableInPolyTime.const false).isOraclePPTOn)

/-- Verifying LogUp lookup membership (with `4 * (|witness| + |table|) ≤ q`) belongs to
`Cslib.Complexity.IP` over the prime-modulus promise domain `PrimeLogUpInstance`. -/
theorem logUp_mem_IP :
    {a : PrimeLogUpInstance |
      4 * (a.val.witness.length + a.val.table.length) ≤ a.val.modulus ∧ a.val.Valid} ∈
      IP encPrimeLogUpInstance := by
  have hV : IsOraclePPTOn encPrimeLogUpInstance encBool (fun a => logUpIPVerifier a.val) :=
    isOraclePPTOn_logUpIPVerifier.preprocess
      (ComputableInPolyTime.of_eq (f := Subtype.val) fun _ => rfl)
  refine mem_IP_of hV ⟨fun a ⟨hm, hvalid⟩ => ?_, fun a hnot P => ?_⟩ le_rfl le_rfl
  · refine ⟨logUpHonestWordProver a.val, ?_⟩
    have hc := logUpWordVerifier_complete (defaultCoinWidth a.val.modulus) a.val a.property hvalid
    have h1 : ((a.val.table.map (Nat.cast : ℕ → ZMod a.val.modulus)).toFinset.card : ℝ≥0∞) /
        a.val.modulus ≤ 1 / 4 := by
      have hcard : (a.val.table.map (Nat.cast : ℕ → ZMod a.val.modulus)).toFinset.card ≤
          a.val.witness.length + a.val.table.length :=
        (List.toFinset_card_le _).trans (by simp)
      refine (ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _).trans ?_
      exact nat_div_le_one_div_four a.property.pos hm
    have htot := (add_le_add h1 (zmod_div_two_pow_defaultCoinWidth_le
      a.val.modulus)).trans one_fourth_add_inv_pow_64_le_one_third
    have hsum : (2 / 3 : ℝ≥0∞) + 1 / 3 = 1 := by
      rw [← ENNReal.add_div]
      norm_num
      exact ENNReal.div_self (by norm_num) (by norm_num)
    have h23 : (2 / 3 : ℝ≥0∞) = 1 - 1 / 3 := by
      have hsub := (ENNReal.add_sub_cancel_right (a := (2 / 3 : ℝ≥0∞)) (b := (1 / 3 : ℝ≥0∞))
        (by finiteness)).symm
      simpa only [hsum] using hsub
    have hcomp : (2 / 3 : ℝ≥0∞) ≤ 1 - (((a.val.table.map
        (Nat.cast : ℕ → ZMod a.val.modulus)).toFinset.card : ℝ≥0∞) / a.val.modulus +
        (a.val.modulus : ℝ≥0∞) / 2 ^ defaultCoinWidth a.val.modulus) :=
      h23.le.trans (tsub_le_tsub_left htot 1)
    simpa [logUpIPVerifier, hm] using hcomp.trans hc
  · by_cases hm : 4 * (a.val.witness.length + a.val.table.length) ≤ a.val.modulus
    · have hbad : ¬ a.val.Valid := fun hv => hnot ⟨hm, hv⟩
      have hs := logUpWordVerifier_sound (defaultCoinWidth a.val.modulus) a.val a.property hbad P
      have hcard : ((a.val.witness.map (Nat.cast : ℕ → ZMod a.val.modulus)).toFinset ∪
          (a.val.table.map (Nat.cast : ℕ → ZMod a.val.modulus)).toFinset).card ≤
          a.val.witness.length + a.val.table.length :=
        (Finset.card_union_le _ _).trans
          (add_le_add ((List.toFinset_card_le _).trans (by simp))
            ((List.toFinset_card_le _).trans (by simp)))
      have h1 : (((a.val.witness.map (Nat.cast : ℕ → ZMod a.val.modulus)).toFinset ∪
          (a.val.table.map (Nat.cast : ℕ → ZMod a.val.modulus)).toFinset).card - 1 : ℝ≥0∞) /
          a.val.modulus ≤ 1 / 4 := by
        refine (ENNReal.div_le_div_right (tsub_le_self.trans (Nat.cast_le.mpr hcard)) _).trans ?_
        exact nat_div_le_one_div_four a.property.pos hm
      have htot := (add_le_add h1 (zmod_div_two_pow_defaultCoinWidth_le
        a.val.modulus)).trans one_fourth_add_inv_pow_64_le_one_third
      simpa [logUpIPVerifier, hm] using hs.trans htot
    · have hz : acceptProb (logUpIPVerifier a.val) P = 0 := by
        refine acceptProb_eq_zero P fun x hx => ?_
        simp only [logUpIPVerifier, decide_eq_false hm, Bool.false_eq_true, ↓reduceIte,
          Prover.run_pure, PMF.mem_support_pure_iff] at hx
        exact (Prod.ext_iff.mp hx).1
      simp [hz]

/-! ### Fiat–Shamir non-interactive completeness and adaptive ROM soundness -/

/-- Random-oracle query type for non-interactive Fiat–Shamir grand-product proofs. -/
abbrev FSGrandProdQuery (q : ℕ) : Type :=
  List (ZMod q) × List (ZMod q)

/-- Fiat–Shamir grand-product verifier in the random-oracle model: queries `γ := H(a, b)` and
tests `∏ (γ + x) = ∏ (γ + y)`. -/
@[expose] def fsGrandProdVerifyROM (q : ℕ) (a b : List (ZMod q)) :
    ProbOracleComp (fun _ : FSGrandProdQuery q => ZMod q) Bool := do
  let γ ← ProbOracleComp.query (a, b)
  return open Classical in decide ((a.map (γ + ·)).prod = (b.map (γ + ·)).prod)

/-- Soundness experiment for an adaptive probabilistic Fiat–Shamir grand-product prover `P`
against degree/length cap `D` in the lazy random-oracle model. -/
@[expose] noncomputable def fsGrandProdGame (q D : ℕ)
    (P : ProbOracleComp (fun _ : FSGrandProdQuery q => ZMod q) (FSGrandProdQuery q)) :
    ProbOracleComp (fun _ : FSGrandProdQuery q => ZMod q) Bool := do
  let ab ← P
  let ok ← fsGrandProdVerifyROM q ab.1 ab.2
  return open Classical in
    decide (Multiset.ofList ab.1 ≠ Multiset.ofList ab.2 ∧ max ab.1.length ab.2.length ≤ D) && ok

/-- Perfect completeness of Fiat–Shamir grand-product verification in the lazy random-oracle
model when `Multiset.ofList a = Multiset.ofList b`. -/
theorem fsGrandProd_complete_rom (q : ℕ) [NeZero q] {a b : List (ZMod q)}
    (hm : Multiset.ofList a = Multiset.ofList b) (cache : List (FSGrandProdQuery q × ZMod q)) :
    ((ProbOracleComp.runWith (memoize fun _ => PMF.uniformOfFintype (ZMod q))
      (fsGrandProdVerifyROM q a b) cache).map Prod.fst) =
      _root_.PMF.pure true := by
  simp only [fsGrandProdVerifyROM, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, _root_.PMF.map_bind]
  refine (Probability.PMF.bind_congr_on_support _ _ (fun _ => _root_.PMF.pure true)
    fun ⟨γ, _⟩ _ => ?_).trans (PMF.bind_const _ _)
  have hmγ : Multiset.ofList (a.map (γ + ·)) = Multiset.ofList (b.map (γ + ·)) := by
    simpa only [Multiset.map_coe] using congrArg (Multiset.map (γ + ·)) hm
  have heq : (a.map (γ + ·)).prod = (b.map (γ + ·)).prod := by
    rw [← Multiset.prod_coe, hmγ, Multiset.prod_coe]
  simp [heq]

/-- **Adaptive soundness of Fiat–Shamir grand products in the lazy random-oracle model**: any
`Q`-query adaptive probabilistic prover wins `fsGrandProdGame q D P` with probability at most
`(Q + 1) * (D / q)`. -/
theorem fsGrandProd_sound_rom_le (q D : ℕ) [Fact (Nat.Prime q)]
    {P : ProbOracleComp (fun _ : FSGrandProdQuery q => ZMod q) (FSGrandProdQuery q)}
    {Q : ℕ} (hQ : P.IsQueryBounded Q) :
    (ProbOracleComp.runWith (memoize fun _ : FSGrandProdQuery q => PMF.uniformOfFintype (ZMod q))
        (fsGrandProdGame q D P) []).toOuterMeasure {r | r.1 = true} ≤
      (Q + 1 : ℝ≥0∞) * ((D : ℝ≥0∞) / q) := by
  let cond (ab : FSGrandProdQuery q) : Prop :=
    Multiset.ofList ab.1 ≠ Multiset.ofList ab.2 ∧ max ab.1.length ab.2.length ≤ D
  let condb (ab : FSGrandProdQuery q) : Bool :=
    open Classical in
    decide (Multiset.ofList ab.1 ≠ Multiset.ofList ab.2 ∧ max ab.1.length ab.2.length ≤ D)
  let check (ab : FSGrandProdQuery q) (γ : ZMod q) : Bool :=
    open Classical in decide ((ab.1.map (γ + ·)).prod = (ab.2.map (γ + ·)).prod)
  let bad (cache : List (FSGrandProdQuery q × ZMod q)) : Prop :=
    ∃ e ∈ cache, cond e.1 ∧ check e.1 e.2 = true
  have hstep : ∀ ab cache, ¬ bad cache →
      (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {v | bad ((ab, v) :: cache)} ≤
        (D : ℝ≥0∞) / q := by
    intro ab cache hgood
    by_cases hcond : cond ab
    · have hsub_v : {v : ZMod q | bad ((ab, v) :: cache)} ⊆
          {v : ZMod q | (ab.1.map (v + ·)).prod = (ab.2.map (v + ·)).prod} := by
        rintro v ⟨e, hmem, hc, hchk⟩
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact of_decide_eq_true hchk
        · exact absurd ⟨e, hrest, hc, hchk⟩ hgood
      have hmono : (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
            {v : ZMod q | bad ((ab, v) :: cache)} ≤
          (PMF.uniformOfFintype (ZMod q)).toOuterMeasure
            {v : ZMod q | (ab.1.map (v + ·)).prod = (ab.2.map (v + ·)).prod} :=
        MeasureTheory.OuterMeasure.mono _ hsub_v
      refine hmono.trans ((toOuterMeasure_grandProd_eval_eq_le hcond.1).trans ?_)
      simpa only [ZMod.card q] using ENNReal.div_le_div_right (Nat.cast_le.mpr hcond.2) (q : ℝ≥0∞)
    · have hzero : {v : ZMod q | bad ((ab, v) :: cache)} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨e, hmem, hc, hchk⟩
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact hcond hc
        · exact hgood ⟨e, hrest, hc, hchk⟩
      simp [hzero]
  have heq : fsGrandProdGame q D P = (do
      let key ← P
      let v ← ProbOracleComp.query key
      return condb key && check key v) := by
    simp only [fsGrandProdGame, fsGrandProdVerifyROM, condb, check, bind_assoc, pure_bind]
  rw [heq]
  exact rom_query_game_sound_le q ((D : ℝ≥0∞) / q) P hQ cond condb
    (fun k hk => of_decide_eq_true hk) check bad (by simp [bad]) hstep
    fun query v _ h1 h2 hmem => ⟨(query, v), hmem, h1, h2⟩

/-- Random-oracle query type for non-interactive Fiat–Shamir LogUp proofs: `((f, t), m)`. -/
abbrev FSLogUpQuery (q : ℕ) : Type :=
  (List (ZMod q) × List (ZMod q)) × List ℕ

/-- Fiat–Shamir LogUp verifier in the random-oracle model: queries `β := H((f, t), m)` and checks
table distinctness, `f.length < q`, bounded multiplicities, pole avoidance, and equality of the
logarithmic-derivative sums. -/
@[expose] def fsLogUpVerifyROM (q : ℕ) [Fact (Nat.Prime q)] (f t : List (ZMod q)) (m : List ℕ) :
    ProbOracleComp (fun _ : FSLogUpQuery q => ZMod q) Bool := do
  let β ← ProbOracleComp.query ((f, t), m)
  return open Classical in decide (logUpVerifyCond q f t m β)

/-- Honest non-interactive Fiat–Shamir LogUp prover returning `m = t.map (f.count ·)` after
evaluating `H((f, t), m)`. -/
@[expose] def fsLogUpProveROM (q : ℕ) (f t : List (ZMod q)) :
    ProbOracleComp (fun _ : FSLogUpQuery q => ZMod q) (List ℕ) := do
  let m := t.map (fun y => f.count y)
  let _ ← ProbOracleComp.query ((f, t), m)
  return m

/-- Soundness experiment for an adaptive probabilistic Fiat–Shamir LogUp prover `P` against
support-union size cap `S` in the lazy random-oracle model. -/
@[expose] noncomputable def fsLogUpGame (q S : ℕ) [Fact (Nat.Prime q)]
    (P : ProbOracleComp (fun _ : FSLogUpQuery q => ZMod q) (FSLogUpQuery q)) :
    ProbOracleComp (fun _ : FSLogUpQuery q => ZMod q) Bool := do
  let ((f, t), m) ← P
  let ok ← fsLogUpVerifyROM q f t m
  return open Classical in
    decide (¬ (t.Nodup ∧ f.length < q ∧ ∀ x ∈ f, x ∈ t) ∧
      (f.toFinset ∪ t.toFinset).card ≤ S) && ok

/-- Statistical completeness of non-interactive Fiat–Shamir LogUp in the lazy random-oracle
model (`≥ 1 - |t.toFinset| / q`). -/
theorem fsLogUp_complete_rom (q : ℕ) [Fact (Nat.Prime q)] {f t : List (ZMod q)}
    (hnodup : t.Nodup) (hf : f.length < q) (hsub : ∀ x ∈ f, x ∈ t) :
    1 - (t.toFinset.card : ℝ≥0∞) / q ≤
      (ProbOracleComp.runWith (memoize fun _ : FSLogUpQuery q => PMF.uniformOfFintype (ZMod q))
        (do
          let m ← fsLogUpProveROM q f t
          fsLogUpVerifyROM q f t m) []).toOuterMeasure {r | r.1 = true} := by
  classical
  let m : List ℕ := t.map (fun y => f.count y)
  simp only [fsLogUpProveROM, fsLogUpVerifyROM, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, memoize, List.lookup_nil,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, _root_.PMF.bind_bind,
    _root_.PMF.pure_bind, List.lookup_cons_self]
  refine Probability.PMF.one_sub_le_toOuterMeasure_of_compl_le _
    ({r : Bool × List (FSLogUpQuery q × ZMod q) | r.1 = true}) ?_
  have hle : (_root_.PMF.bind (PMF.uniformOfFintype (ZMod q)) fun β =>
      _root_.PMF.pure (decide (logUpVerifyCond q f t m β),
        [(((f, t), m), β)])).toOuterMeasure {r | r.1 = true}ᶜ ≤
      (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {β : ZMod q | ∀ y ∈ t, β + y ≠ 0}ᶜ := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    refine tsum_le_tsum fun β => ?_
    by_cases htβ : ∀ y ∈ t, β + y ≠ 0
    · rw [PMF.toOuterMeasure_pure_apply,
        decide_eq_true (logUpVerifyCond_honest hnodup hf hsub htβ)]
      simp
    · simp only [show β ∈ {β : ZMod q | ∀ y ∈ t, β + y ≠ 0}ᶜ from htβ, Set.indicator_of_mem]
      exact mul_le_of_le_one_right zero_le (Probability.PMF.toOuterMeasure_le_one _ _)
  refine hle.trans (uniform_pole_avoidance_compl_le q t)

/-- **Adaptive soundness of Fiat–Shamir LogUp in the lazy random-oracle model**: any `Q`-query
adaptive probabilistic prover wins `fsLogUpGame q S P` with probability at most
`(Q + 1) * ((S - 1) / q)`. -/
theorem fsLogUp_sound_rom_le (q S : ℕ) [Fact (Nat.Prime q)]
    {P : ProbOracleComp (fun _ : FSLogUpQuery q => ZMod q) (FSLogUpQuery q)}
    {Q : ℕ} (hQ : P.IsQueryBounded Q) :
    (ProbOracleComp.runWith (memoize fun _ : FSLogUpQuery q => PMF.uniformOfFintype (ZMod q))
        (fsLogUpGame q S P) []).toOuterMeasure {r | r.1 = true} ≤
      (Q + 1 : ℝ≥0∞) * (((S : ℝ≥0∞) - 1) / q) := by
  classical
  let cond (ftm : FSLogUpQuery q) : Prop :=
    ¬ (ftm.1.2.Nodup ∧ ftm.1.1.length < q ∧ ∀ x ∈ ftm.1.1, x ∈ ftm.1.2) ∧
      (ftm.1.1.toFinset ∪ ftm.1.2.toFinset).card ≤ S
  let condb (ftm : FSLogUpQuery q) : Bool := decide (cond ftm)
  let check (ftm : FSLogUpQuery q) (β : ZMod q) : Bool :=
    decide (logUpVerifyCond q ftm.1.1 ftm.1.2 ftm.2 β)
  let bad (cache : List (FSLogUpQuery q × ZMod q)) : Prop :=
    ∃ e ∈ cache, cond e.1 ∧ check e.1 e.2 = true
  have hstep : ∀ ftm cache, ¬ bad cache →
      (PMF.uniformOfFintype (ZMod q)).toOuterMeasure {v | bad ((ftm, v) :: cache)} ≤
        ((S : ℝ≥0∞) - 1) / q := by
    rintro ⟨⟨f, t⟩, m⟩ cache hgood
    by_cases hpre : t.Nodup ∧ f.length < q ∧ m.length = t.length ∧
        (∀ j : Fin t.length, m.getD j.val 0 < q) ∧ (∃ x ∈ f, x ∉ t) ∧
        (f.toFinset ∪ t.toFinset).card ≤ S
    · rcases hpre with ⟨hnodup, hf, _, hm_lt, hex, hcap⟩
      have hsub_v : {v : ZMod q | bad ((((f, t), m), v) :: cache)} ⊆
          {v : ZMod q | (∀ x ∈ f, v + x ≠ 0) ∧ (∀ y ∈ t, v + y ≠ 0) ∧
            logUpWitnessEval f v = logUpTableEval t (fun j => m.getD j.val 0) v} := by
        rintro v ⟨e, hmem, hc, hchk⟩
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact (of_decide_eq_true hchk).2.2.2.2
        · exact absurd ⟨e, hrest, hc, hchk⟩ hgood
      have hU := toOuterMeasure_logUp_eval_eq_le hnodup hf hm_lt (Or.inl hex)
      rw [ennreal_cast_sub_one] at hU
      exact (MeasureTheory.OuterMeasure.mono _ hsub_v).trans (hU.trans
        (ENNReal.div_le_div_right (tsub_le_tsub_right (Nat.cast_le.mpr hcap) 1) (q : ℝ≥0∞)))
    · have hzero : {v : ZMod q | bad ((((f, t), m), v) :: cache)} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨e, hmem, hc, hchk⟩
        rcases List.mem_cons.mp hmem with rfl | hrest
        · have hv' := of_decide_eq_true hchk
          have hex : ∃ x ∈ f, x ∉ t := by
            by_contra hno
            push Not at hno
            exact hc.1 ⟨hv'.1, hv'.2.1, hno⟩
          exact hpre ⟨hv'.1, hv'.2.1, hv'.2.2.1, hv'.2.2.2.1, hex, hc.2⟩
        · exact hgood ⟨e, hrest, hc, hchk⟩
      simp [hzero]
  have heq : fsLogUpGame q S P = (do
      let key ← P
      let v ← ProbOracleComp.query key
      return condb key && check key v) := by
    simp only [fsLogUpGame, fsLogUpVerifyROM, condb, cond, check, bind_assoc, pure_bind]
  rw [heq]
  exact rom_query_game_sound_le q (((S : ℝ≥0∞) - 1) / q) P hQ cond condb
    (fun k hk => of_decide_eq_true hk) check bad (by simp [bad]) hstep
    fun query v _ h1 h2 hmem => ⟨(query, v), hmem, h1, h2⟩

/-! ### Negative refutation -/

/-- Modulus values `q ≤ 1` are deterministically rejected with acceptance probability `0`. -/
theorem grandProdWordVerifier_le_one_rejects (coinWidth : ℕ) (inst : GrandProdInstance)
    (hq : inst.modulus ≤ 1) (P : Complexity.Prover Unit) :
    Complexity.acceptProb (grandProdWordVerifier coinWidth inst) P = 0 := by
  refine acceptProb_eq_zero P fun x hx => ?_
  have hnot : ¬ (1 < inst.modulus) := by omega
  simp only [grandProdWordVerifier, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte,
    Prover.run_pure, PMF.mem_support_pure_iff] at hx
  exact (Prod.ext_iff.mp hx).1

end Cslib.Crypto.LogUp
