/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.UniformLearning.CIKK.Learner
public import CslibFrontier.MachineLearning.UniformLearning.NonadaptiveCircuit
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.DirectProduct.Complexity
import CslibFrontier.Computability.Circuit.Complexity.Composition
import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.Circuit
import CslibFrontier.MachineLearning.UniformLearning.CIKK.Complexity
import CslibFrontier.Tactic.NatLog

/-!
# Non-Adaptive Circuit Size Bounds for the CIKK Learner

This module establishes non-adaptive De Morgan circuit bounds (`QueryLearner.HasCircuit`) for the
three stages of the library's `p = 2` CIKK learner (`nwLearner`, `ampLearner`, and
`QueryLearner.bestOf`), yielding a closed-form non-adaptive query and circuit-size bound for
`cikkLearner` (`Cslib.MachineLearning.UniformLearning.hasCircuit_cikkLearner_two_pow`). Together
with `QueryLearner.HasCircuit.exists_oracleCircuit`, this gives per-seed non-adaptive oracle
circuits in the sense of [Chen et al., Definition 3, p. 12]
[ChenHiraharaOliveiraPichRajgopalSanthanam2020] as a step toward the CIKK learning-from-natural-
proofs theorem [Carmosino, Impagliazzo, Kabanets and Kolokolova, Theorem 5.1, p. 10:19]
[CarmosinoImpagliazzoKabanetsKolokolova2016] (tracked on
[#4634](https://github.com/cslib-community/cslib-frontier/issues/4634) and
[#798](https://github.com/cslib-community/cslib-frontier/issues/798)).

This is a circuit-size step for `cikkLearner`, not Theorem 5.1 itself or a uniform running-time
certificate. Model boundaries and open gaps:
* **Per seed.** As in `QueryLearner.HasCircuit`, the circuit may depend on the learner's seed,
  which is fixed first.
* **Evaluation, not description.** The circuit computes the hypothesis at `x` from the query
  answers and `x`, rather than outputting a description of a hypothesis circuit.
* **De Morgan size only.** Size is measured in De Morgan gates (`Circuits.complexity`) with this
  library's constants (not tight; the threshold-comparison selection circuit gives an `(h + 1) ^ 5`
  confidence factor). Circuit depth and uniform running time (`IsOraclePPTOn`) are not certified
  (open on [#798](https://github.com/cslib-community/cslib-frontier/issues/798) and
  [#4634](https://github.com/cslib-community/cslib-frontier/issues/4634)).
* **Single slice, `p = 2`.** `cikkLearner` takes a test on `2 ^ ℓ` bits for `p = 2` rather than a
  natural property family (open on
  [#4635](https://github.com/cslib-community/cslib-frontier/issues/4635)).

## Main definitions

* `Cslib.MachineLearning.UniformLearning.ampCircuitBound`: explicit circuit size bound for
  `ampLearner`.
* `Cslib.MachineLearning.UniformLearning.bestOfCircuitBound`: explicit circuit size bound for
  `QueryLearner.bestOf`.

## Main results

* `Cslib.MachineLearning.UniformLearning.hasCircuit_nwLearner`: `nwLearner` has a small
  non-adaptive circuit.
* `Cslib.MachineLearning.UniformLearning.hasCircuit_ampLearner`: `ampLearner` preserves
  `QueryLearner.HasCircuit`.
* `Cslib.MachineLearning.UniformLearning.hasCircuit_bestOf`: `QueryLearner.bestOf` preserves
  `QueryLearner.HasCircuit`.
* `Cslib.MachineLearning.UniformLearning.hasCircuit_cikkLearner_two_pow`: closed-form non-adaptive
  query and circuit size bound for `cikkLearner`.

## References

* [M. L. Carmosino, R. Impagliazzo, V. Kabanets and A. Kolokolova,
  *Learning Algorithms from Natural Proofs*][CarmosinoImpagliazzoKabanetsKolokolova2016]
* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal and R. Santhanam,
  *Beyond Natural Proofs: Hardness Magnification and Locality*]
  [ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

public section

namespace Cslib.MachineLearning.UniformLearning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.DirectProduct
open Cslib.Crypto.PRG Cslib.Crypto.PRG.NisanWigderson Cslib.MachineLearning.UniformLearning
open Finset

/-! ### Stage 1: `nwLearner` has a small non-adaptive circuit -/

/-- **Non-adaptive circuit bound for `nwLearner`**: on every trial `t`, the Nisan–Wigderson
reconstruction queries at most `m * 2 ^ a` fixed points and computes its hypothesis from the
answers and input with a De Morgan circuit of size at most
`complexity(test) + m * (2 ^ a * (2 * a + 3) + 1) + 1`. -/
theorem hasCircuit_nwLearner {ℓ n a m : ℕ} (D : Design ℓ n a m) (test : BooleanFunction m) :
    (nwLearner D test).HasCircuit (m * 2 ^ a)
      (complexity interpretation (single test) + m * (2 ^ a * (2 * a + 3) + 1) + 1) := by
  intro t
  obtain ⟨F, hF_comp, hF_eval⟩ :=
    complexity_trialGuess_answers_le D test t (length_trialPoints_le D t)
  let pts : Fin (m * 2 ^ a) → BitString n := fun i =>
    if hi : i.val < (trialPoints D t).length then (trialPoints D t)[i.val] else fun _ => false
  refine ⟨pts, F, hF_comp, fun f x => ?_⟩
  rw [eval_nwLearner]
  exact hF_eval f (fun i => f (pts i)) (fun i hi => by simp [pts, hi]) x

/-! ### Stage 2: `ampLearner` preserves `HasCircuit` -/

/-- Explicit circuit size bound for `ampLearner A s m K` given `A.HasCircuit q S`. -/
@[expose] def ampCircuitBound (k q S s m K : ℕ) : ℕ :=
  m * (s + 1) *
    (2 * ((2 ^ K - 1) * (q * (4 * k + 1) + S + 1) +
      (4 + 2 * (2 ^ K - 1) * (2 ^ K + 1))) + 10) + 1

/-- Circuit complexity of computing the inner product `v ⬝ᵥ mask` of a `k`-bit subvector of an
`N`-bit input against a fixed `mask : BitString k`. -/
private theorem complexity_dotProduct_const_le {N k : ℕ} (idx : Fin k → Fin N)
    (mask : BitString k) :
    complexity interpretation
        (single fun w : BitString N => (fun r => w (idx r)) ⬝ᵥ mask) ≤ 4 * k + 1 := by
  classical
  let active : Finset (Fin k) := Finset.univ.filter fun r => mask r = true
  have hsyn := Synthesis.sum (s := inputs N) active (fun r w => w (idx r)) (fun _ => 0)
    fun r _ => Synthesis.of_mem ⟨idx r, rfl⟩
  have hfun : (fun w : BitString N => ∑ r ∈ active, w (idx r)) =
      fun w => (fun r => w (idx r)) ⬝ᵥ mask := funext fun w => by
    rw [dotProduct, Finset.sum_filter]
    exact Finset.sum_congr rfl fun r _ => by cases mask r <;> cases w (idx r) <;> rfl
  refine (hfun ▸ hsyn).complexity_le.trans ?_
  have : #active ≤ k := (Finset.card_le_univ active).trans_eq (Fintype.card_fin k)
  simp only [zero_add, Finset.sum_const, smul_eq_mul]
  omega

/-- **Non-adaptive circuit preservation for `ampLearner`**: if `A` has a non-adaptive circuit of
size `S` making `q` queries to `glAmp f k`, then `ampLearner A s m K` has a non-adaptive circuit
of size `ampCircuitBound k q S s m K` making `q * k` queries to `f`. -/
theorem hasCircuit_ampLearner {n k q S s m K : ℕ} {Ω : Type*}
    {A : QueryLearner (Fin (k * n + k)) Ω} (hA : A.HasCircuit q S) :
    (ampLearner A s m K).HasCircuit (q * k) (ampCircuitBound k q S s m K) := by
  rintro ⟨ω, ⟨masks, guess⟩, P, b₀, v⟩
  obtain ⟨ptsA, FA, hFA_comp, hFA_eval⟩ := hA ω
  let pts : Fin (q * k) → BitString n := fun p =>
    let ij := finProdFinEquiv.symm p
    BitString.block (fun a => ptsA ij.1 (Fin.castAdd k a)) ij.2
  let ansMap (w : BitString (q * k)) : BitString q := fun i =>
    (fun r : Fin k => w (finProdFinEquiv (i, r))) ⬝ᵥ
      (fun r : Fin k => ptsA i (Fin.natAdd (k * n) r))
  have hansMap_comp : complexity interpretation ansMap ≤ q * (4 * k + 1) :=
    (complexity_pi_le (I := interpretation) (fun i w => ansMap w i)).trans <|
      (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        complexity_dotProduct_const_le (fun r => finProdFinEquiv (i, r)) _).trans_eq (by simp)
  let Fgl : BooleanFunction (q * k + (k * n + k)) := fun wy =>
    FA (Fin.append (ansMap (wy ∘ Fin.castAdd (k * n + k))) (wy ∘ Fin.natAdd (q * k)))
  have hFgl_comp : complexity interpretation (single Fgl) ≤ q * (4 * k + 1) + S := by
    have hcomp := complexity_comp_le (I := interpretation)
      (fun wy : BitString (q * k + (k * n + k)) =>
        Fin.append (ansMap (wy ∘ Fin.castAdd (k * n + k))) (wy ∘ Fin.natAdd (q * k))) (single FA)
    have happ := complexity_append_le (I := interpretation)
      (fun wy : BitString (q * k + (k * n + k)) => ansMap (wy ∘ Fin.castAdd (k * n + k)))
      (fun wy : BitString (q * k + (k * n + k)) => wy ∘ Fin.natAdd (q * k))
    have hwire := complexity_comp_wiring_le (I := interpretation) (Fin.castAdd (k * n + k)) ansMap
    rw [complexity_wiring, add_zero] at happ
    exact hcomp.trans (Nat.add_le_add (happ.trans (hwire.trans hansMap_comp)) hFA_comp)
  let C' (w : BitString (q * k)) (y : Fin k → BitString n) : BitString k :=
    glAmpCandidate (fun u => Fgl (Fin.append w u)) masks guess y
  let Famp : BooleanFunction (q * k + n) := fun wx =>
    dpDecode (C' fun i => wx (Fin.castAdd n i)) false (P : Finset (Fin k)) b₀ v
      fun i => wx (Fin.natAdd (q * k) i)
  have hFamp_comp : complexity interpretation (single Famp) ≤ ampCircuitBound k q S s m K :=
    (Finset.mem_powersetCard.1 P.property).2 ▸
      complexity_dpDecode_answers_le C' false (P : Finset (Fin k)) b₀ v
        fun j => complexity_glAmpCandidate_answers_apply_le hFgl_comp masks guess j
  refine ⟨pts, Famp, hFamp_comp, fun f x => ?_⟩
  rw [eval_ampLearner]
  have hpred : (A ω).eval (glAmp f k) = fun u => Fgl (Fin.append (fun p => f (pts p)) u) :=
    funext fun u => (hFA_eval _ _).trans <| congrArg FA <| funext <|
      Fin.addCases
        (fun i => by simp only [Fin.append_left, Function.comp_apply, ansMap, pts, glAmp,
          Equiv.symm_apply_apply])
        (fun a => by simp only [Fin.append_right, Function.comp_apply])
  simp only [Famp, C', Fin.append_left, Fin.append_right, hpred]

/-! ### Stage 3: `QueryLearner.bestOf` preserves `HasCircuit` -/

/-- Explicit circuit size bound for `QueryLearner.bestOf A k t` given `A.HasCircuit q S`. -/
@[expose] def bestOfCircuitBound (k t S : ℕ) : ℕ :=
  let cThr := t * (S + 7) + (2 + t * (2 * (t + 2)))
  let cLe := (t + 1) * (2 * cThr + 3) + 1
  let cWin := k * (cLe + 2) + 1
  k * (cWin + S + 2) + 1

/-- **Best-of-`k` selector circuit**: given `k` candidate Boolean functions of size at most `S` and
`k × t` vote-indicator bits of size at most `S + 7`, there is a De Morgan circuit of size at most
`bestOfCircuitBound k t S` outputting the value of the first candidate maximizing its vote
weight. -/
private theorem exists_bestOfSelector {N k t S : ℕ}
    (val : Fin k → BooleanFunction N) (hit : Fin k → Fin t → BooleanFunction N)
    (hval : ∀ j, complexity interpretation (single (val j)) ≤ S)
    (hhit : ∀ j i, complexity interpretation (single (hit j i)) ≤ S + 7) :
    ∃ F : BooleanFunction N, complexity interpretation (single F) ≤ bestOfCircuitBound k t S ∧
      ∀ (z : BitString N) (j₀ : Fin k),
        (∀ j', if j'.val < j₀.val then
            BitString.weight (fun i => hit j' i z) < BitString.weight (fun i => hit j₀ i z)
          else
            BitString.weight (fun i => hit j' i z) ≤ BitString.weight (fun i => hit j₀ i z)) →
        F z = val j₀ z := by
  let cThr := t * (S + 7) + (2 + t * (2 * (t + 2)))
  let thr (j : Fin k) (r : Fin (t + 1)) : BooleanFunction N := fun z =>
    threshold t r.val fun i => hit j i z
  have hthr_comp (j : Fin k) (r : Fin (t + 1)) :
      complexity interpretation (single (thr j r)) ≤ cThr :=
    complexity_threshold_pi_le_of_le (hit j) (hhit j)
  let cLe := (t + 1) * (2 * cThr + 3) + 1
  let leCnt (j₁ j₂ : Fin k) : BooleanFunction N := fun z =>
    decide (∀ r ∈ (Finset.univ : Finset (Fin (t + 1))), (!thr j₁ r z || thr j₂ r z) = true)
  have hleCnt_comp (j₁ j₂ : Fin k) : complexity interpretation (single (leCnt j₁ j₂)) ≤ cLe := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      complexity_decide_forall_mem_le (Finset.univ : Finset (Fin (t + 1)))
        (fun r z => !thr j₁ r z || thr j₂ r z) (c := 2 * cThr + 2) fun r _ => by
          grw [complexity_or_le, complexity_not_le, hthr_comp, hthr_comp]
          omega
  let cWin := k * (cLe + 2) + 1
  let isWin (j : Fin k) : BooleanFunction N := fun z =>
    decide (∀ j' ∈ (Finset.univ : Finset (Fin k)),
      (if j'.val < j.val then !leCnt j j' z else leCnt j' j z) = true)
  have hisWin_comp (j : Fin k) : complexity interpretation (single (isWin j)) ≤ cWin := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      complexity_decide_forall_mem_le (Finset.univ : Finset (Fin k))
        (fun j' z => if j'.val < j.val then !leCnt j j' z else leCnt j' j z) (c := cLe + 1)
        fun j' _ => by
          split_ifs
          · exact (complexity_not_le _).trans (Nat.add_le_add_right (hleCnt_comp j j') 1)
          · exact (hleCnt_comp j' j).trans (Nat.le_succ _)
  let F : BooleanFunction N := fun z =>
    decide (∃ j ∈ (Finset.univ : Finset (Fin k)), (isWin j z && val j z) = true)
  refine ⟨F, ?_, fun z j₀ hj₀ => ?_⟩
  · simpa only [bestOfCircuitBound, Finset.card_univ, Fintype.card_fin] using
      complexity_decide_exists_mem_le (Finset.univ : Finset (Fin k))
        (fun j z => isWin j z && val j z) (c := cWin + S + 1) fun j _ => by
          grw [complexity_and_le, hisWin_comp, hval]
  · set w : Fin k → ℕ := fun j => BitString.weight (fun i => hit j i z)
    have hleCnt_val (j₁ j₂ : Fin k) : leCnt j₁ j₂ z = true ↔ w j₁ ≤ w j₂ := by
      simp only [leCnt, thr, decide_eq_true_eq, Finset.mem_univ, forall_const, Bool.or_eq_true,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, threshold_eq_true_iff]
      refine ⟨fun hall => ?_, fun hle r => by dsimp only [w] at hle; omega⟩
      have hle_t : w j₁ ≤ t :=
        (BitString.weight_le (fun i => hit j₁ i z)).trans_eq (Fintype.card_fin t)
      exact (hall ⟨_, Nat.lt_succ_of_le hle_t⟩).resolve_left (not_not.2 le_rfl)
    have hisWin_val (j : Fin k) : isWin j z = true ↔ j = j₀ := by
      simp only [isWin, decide_eq_true_eq, Finset.mem_univ, forall_const]
      have hcond (j' : Fin k) :
          (if j'.val < j.val then !leCnt j j' z else leCnt j' j z) = true ↔
            if j'.val < j.val then w j' < w j else w j' ≤ w j := by
        split_ifs
        · simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hleCnt_val, not_le]
        · exact hleCnt_val j' j
      simp only [hcond]
      refine ⟨fun hj => Fin.ext ?_, fun h => h ▸ hj₀⟩
      have h1 := hj j₀
      have h2 := hj₀ j
      dsimp only [w] at h1
      split_ifs at h1 h2 <;> omega
    rw [Bool.eq_iff_iff]
    simp only [F, decide_eq_true_eq, Finset.mem_univ, true_and, Bool.and_eq_true, hisWin_val]
    exact ⟨fun ⟨_, h, hv⟩ => h ▸ hv, fun hv => ⟨j₀, rfl, hv⟩⟩

/-- **Non-adaptive circuit preservation for `QueryLearner.bestOf`**: if `A` has a non-adaptive
circuit of size `S` making `q` queries, then `QueryLearner.bestOf A k t` has a non-adaptive circuit
of size `bestOfCircuitBound k t S` making `k * q + t` queries. -/
theorem hasCircuit_bestOf {n q S k t : ℕ} [NeZero k] {Ω : Type*} {A : QueryLearner (Fin n) Ω}
    (hA : A.HasCircuit q S) :
    (QueryLearner.bestOf A k t).HasCircuit (k * q + t) (bestOfCircuitBound k t S) := by
  rintro ⟨ω, sample⟩
  choose ptsA FA hFA_comp hFA_eval using fun j : Fin k => hA (ω j)
  let pts : Fin (k * q + t) → BitString n :=
    Fin.append (fun p => ptsA (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) sample
  let ansWire (j : Fin k) (a : Fin q) : Fin ((k * q + t) + n) :=
    Fin.castAdd n (Fin.castAdd t (finProdFinEquiv (j, a)))
  let evalRun (j : Fin k) : BooleanFunction ((k * q + t) + n) := fun zx =>
    FA j (zx ∘ Fin.append (ansWire j) (Fin.natAdd (k * q + t)))
  let evalAt (j : Fin k) (i : Fin t) : BooleanFunction ((k * q + t) + n) := fun zx =>
    FA j (substitute (Fin.append (Sum.inl ∘ ansWire j) (Sum.inr ∘ sample i)) zx)
  let eqBit (j : Fin k) (i : Fin t) : BooleanFunction ((k * q + t) + n) := fun zx =>
    !(evalAt j i zx ^^ zx (Fin.castAdd n (Fin.natAdd (k * q) i)))
  have heqBit_comp (j : Fin k) (i : Fin t) :
      complexity interpretation (single (eqBit j i)) ≤ S + 7 :=
    (complexity_not_xor_substitute_le _ (FA j) _).trans (Nat.add_le_add_right (hFA_comp j) 7)
  obtain ⟨Fbest, hFbest_comp, hFbest_eval⟩ := exists_bestOfSelector evalRun eqBit
    (fun j => (complexity_comp_wiring_le (I := interpretation) _ (single (FA j))).trans
      (hFA_comp j)) heqBit_comp
  refine ⟨pts, Fbest, hFbest_comp, fun f x => ?_⟩
  rw [QueryLearner.eval_bestOf]
  set zx : BitString ((k * q + t) + n) := Fin.append (fun p => f (pts p)) x
  set hs : Fin k → BooleanFunction n := fun j => (A (ω j)).eval f
  have hans (j : Fin k) (a : Fin q) : zx (ansWire j a) = f (ptsA j a) := by
    simp only [zx, ansWire, pts, Fin.append_left, Equiv.symm_apply_apply]
  have hevalRun_val (j : Fin k) : evalRun j zx = hs j x := by
    rw [show hs j x = _ from hFA_eval j f x]
    exact congrArg (FA j) (funext (Fin.addCases (fun a => by simp [hans]) (fun b => by simp [zx])))
  have hweight (j : Fin k) :
      BitString.weight (fun i => eqBit j i zx) = QueryLearner.agreeCount f (hs j) sample := by
    have heqBit_val (i : Fin t) : eqBit j i zx = decide (hs j (sample i) = f (sample i)) := by
      have hat : evalAt j i zx = hs j (sample i) := by
        rw [show hs j (sample i) = _ from hFA_eval j f (sample i)]
        exact congrArg (FA j) (funext (Fin.addCases
          (fun a => by simp [substitute, hans]) (fun b => by simp [substitute])))
      simp only [eqBit, hat, zx, Fin.append_left, pts, Fin.append_right]
      cases hs j (sample i) <;> cases f (sample i) <;> rfl
    simp only [BitString.weight, heqBit_val, QueryLearner.agreeCount_eq_card, decide_eq_true_eq]
  change hs _ x = _
  rw [← hevalRun_val]
  refine (hFbest_eval zx (QueryLearner.selectBest f hs sample) ?_).symm
  simpa only [hweight] using (QueryLearner.selectBest_eq_iff f hs sample _).1 rfl

/-! ### Stage 4: Closed-form non-adaptive circuit bound for `cikkLearner` -/

private theorem ampCircuitBound_poly_le (k q S s m K : ℕ) :
    ampCircuitBound k q S s m K ≤
      32 * m * (s + 1) * (2 ^ K) ^ 2 * (q * (4 * k + 1) + S + 1) + 1 := by
  simp only [ampCircuitBound]
  set B := 2 ^ K with hB
  set X := q * (4 * k + 1) + S + 1
  have hgl := glCandidateTerm_le K X
  rw [← hB] at hgl
  have h3 : B ^ 2 ≤ B ^ 2 * X := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h4 : 1 ≤ B ^ 2 := Nat.one_le_pow 2 B (Nat.two_pow_pos _)
  have hInner : 2 * ((B - 1) * X + (4 + 2 * (B - 1) * (B + 1))) + 10 ≤ 32 * B ^ 2 * X := by
    have : 32 * B ^ 2 * X = 32 * (B ^ 2 * X) := by ring
    omega
  exact Nat.add_le_add_right ((Nat.mul_le_mul_left _ hInner).trans_eq (by ring)) 1

private theorem bestOfCircuitBound_poly_le (R T S : ℕ) :
    bestOfCircuitBound R T S ≤ 16 * (R + 1) ^ 2 * (T + 2) ^ 3 * (S + 10) := by
  simp only [bestOfCircuitBound]
  set cThr := T * (S + 7) + (2 + T * (2 * (T + 2)))
  set cLe := (T + 1) * (2 * cThr + 3) + 1
  set cWin := R * (cLe + 2) + 1
  set A := (T + 2) ^ 2 * (S + 10)
  have hstep {x y k M : ℕ} (hy : y ≤ k * M) (hM : 1 ≤ k * M) :
      x * y + 1 ≤ k * ((x + 1) * M) := by
    have : (x + 1) * (k * M) = k * ((x + 1) * M) := by ring
    rw [← this, add_one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left x hy) hM
  have hA : 4 * (S + 10) ≤ A :=
    Nat.mul_le_mul_right (S + 10) (Nat.pow_le_pow_left (by omega : 2 ≤ T + 2) 2)
  have hB : A ≤ (T + 2) * A := Nat.le_mul_of_pos_left A (by omega)
  have hC : (T + 2) * A ≤ (R + 1) * ((T + 2) * A) := Nat.le_mul_of_pos_left _ (by omega)
  have h1 : T * (S + 7) ≤ A :=
    calc T * (S + 7) ≤ (T + 2) * (S + 10) := by gcongr <;> omega
      _ ≤ (T + 2) * ((T + 2) * (S + 10)) := Nat.le_mul_of_pos_left _ (by omega)
      _ = A := by simp only [A]; ring
  have h2 : 2 + T * (2 * (T + 2)) ≤ A :=
    calc 2 + T * (2 * (T + 2)) ≤ 4 * (T + 2) + T * (2 * (T + 2)) := by omega
      _ = 2 * (T + 2) ^ 2 := by ring
      _ ≤ A := (Nat.mul_le_mul_right _ (by omega : 2 ≤ S + 10)).trans_eq (by simp only [A]; ring)
  have hcLe : cLe ≤ 5 * ((T + 2) * A) := hstep (by omega) (by omega)
  have hcWin : cWin ≤ 6 * ((R + 1) * ((T + 2) * A)) := hstep (by omega) (by omega)
  have hfin : R * (cWin + S + 2) + 1 ≤ 7 * ((R + 1) * ((R + 1) * ((T + 2) * A))) :=
    hstep (by omega) (by omega)
  have hmul : 7 * ((R + 1) * ((R + 1) * ((T + 2) * A))) =
      7 * ((R + 1) ^ 2 * (T + 2) ^ 3 * (S + 10)) := by simp only [A]; ring
  exact hfin.trans <| hmul.le.trans <|
    (Nat.mul_le_mul_right _ (by decide : 7 ≤ 16)).trans_eq (by ring)

/-- Adding a constant bounded by `2 ^ a` doubles a `m * 2 ^ a` bound when `m ≥ 1`. -/
private theorem add_le_mul_two_pow_succ {x d m a : ℕ} (hx : x ≤ m * 2 ^ a) (hm : 1 ≤ m)
    (hd : d ≤ 2 ^ a) : x + d ≤ m * 2 ^ (a + 1) := by
  have : d ≤ m * 2 ^ a := hd.trans (Nat.le_mul_of_pos_left _ hm)
  rw [pow_succ']
  have : m * (2 * 2 ^ a) = 2 * (m * 2 ^ a) := by ring
  omega

/-- Pure-`ℕ` closed-form bound on the composed CIKK non-adaptive circuit size bound: for any
`c_not ≤ c + 1`, the composed `bestOfCircuitBound` / `ampCircuitBound` size is at most
`(h + 1) ^ 5 * 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) * (c + 1)`. -/
private theorem cikkCircuitBound_le_two_pow (ℓ e g h c c_not : ℕ) (hc_not : c_not ≤ c + 1) :
    bestOfCircuitBound (cikkRuns e g h) (cikkSamples e g h)
      (ampCircuitBound (cikkK e g) (2 ^ ℓ * 2 ^ (ℓ - 1))
        (c_not + 2 ^ ℓ * (2 ^ (ℓ - 1) * (2 * (ℓ - 1) + 3) + 1) + 1)
        (cikkFixed e g) (cikkTrials e g) (cikkMasks e g)) ≤
      (h + 1) ^ 5 * 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) * (c + 1) := by
  set q_nw := 2 ^ ℓ * 2 ^ (ℓ - 1)
  set S_nw := c_not + 2 ^ ℓ * (2 ^ (ℓ - 1) * (2 * (ℓ - 1) + 3) + 1) + 1
  set X := q_nw * (4 * cikkK e g + 1) + S_nw + 1
  set S_amp :=
    ampCircuitBound (cikkK e g) q_nw S_nw (cikkFixed e g) (cikkTrials e g) (cikkMasks e g)
  have hX : X ≤ (c + 1) * 2 ^ (g + 2 * e + 3 * ℓ + 20) := by
    have hq : q_nw ≤ 2 ^ (2 * ℓ) := (pow_add 2 ℓ (ℓ - 1)).symm.le.trans (by nat_log)
    have h4K : 4 * cikkK e g + 1 ≤ 2 ^ (2 * e + g + 18) :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (cikkK_le_two_pow e g)) 1).trans
        ((Nat.add_le_add_left (by nat_log : 1 ≤ 2 ^ (2 * e + g + 17)) _).trans_eq (by ring))
    have ht1 : q_nw * (4 * cikkK e g + 1) ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18) :=
      (Nat.mul_le_mul hq h4K).trans ((pow_add 2 _ _).symm.le.trans (by nat_log))
    have hnw : 2 ^ ℓ * (2 ^ (ℓ - 1) * (2 * (ℓ - 1) + 3) + 1) ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18) :=
      (nwTerm_le ℓ).trans (by nat_log)
    have h2 : 2 * (c + 1) ≤ (c + 1) * 2 ^ (g + 2 * e + 3 * ℓ + 18) :=
      (Nat.mul_le_mul_right (c + 1) (by nat_log : 2 ≤ 2 ^ (g + 2 * e + 3 * ℓ + 18))).trans_eq
        (mul_comm _ _)
    have hc : 2 ^ (g + 2 * e + 3 * ℓ + 18) ≤ (c + 1) * 2 ^ (g + 2 * e + 3 * ℓ + 18) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos c)
    have hpow : (c + 1) * 2 ^ (g + 2 * e + 3 * ℓ + 20) =
        4 * ((c + 1) * 2 ^ (g + 2 * e + 3 * ℓ + 18)) := by ring
    omega
  have hS10 : S_amp + 10 ≤ (c + 1) * 2 ^ (12 * g + 11 * e + 3 * ℓ + 99) := by
    have hM : 2 ^ cikkMasks e g ≤ 2 ^ (3 * g + 2 * e + 17) :=
      Nat.pow_le_pow_right (by decide) (cikkMasks_le e g)
    have hT := cikkTrials_le_two_pow e g
    have hF := cikkFixed_succ_le_two_pow e g
    have hmain : 32 * cikkTrials e g * (cikkFixed e g + 1) * (2 ^ cikkMasks e g) ^ 2 * X ≤
        (c + 1) * 2 ^ (12 * g + 11 * e + 3 * ℓ + 98) :=
      calc 32 * cikkTrials e g * (cikkFixed e g + 1) * (2 ^ cikkMasks e g) ^ 2 * X
          ≤ 32 * 2 ^ (4 * g + 3 * e + 26) * 2 ^ (g + 2 * e + 13) *
              (2 ^ (3 * g + 2 * e + 17)) ^ 2 * ((c + 1) * 2 ^ (g + 2 * e + 3 * ℓ + 20)) := by
            gcongr
        _ = (c + 1) * 2 ^ (12 * g + 11 * e + 3 * ℓ + 98) := by ring
    exact (Nat.add_le_add_right (ampCircuitBound_poly_le ..) 10).trans <|
      (Nat.add_assoc _ 1 10).le.trans <| add_le_mul_two_pow_succ hmain (Nat.succ_pos c) (by nat_log)
  have hR1 := add_le_mul_two_pow_succ (d := 1) (cikkRuns_le e g h) (Nat.succ_pos h) (by nat_log)
  have hT2 := add_le_mul_two_pow_succ (d := 2) (cikkSamples_le_two_pow e g h) (Nat.succ_pos h)
    (by nat_log)
  have hpow : 16 * (2 ^ (9 * g + 4 * e + 44)) ^ 2 * (2 ^ (9 * g + 6 * e + 50)) ^ 3 *
      2 ^ (12 * g + 11 * e + 3 * ℓ + 99) ≤ 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    nat_log
  have hmul (x y z : ℕ) : 16 * ((h + 1) * x) ^ 2 * ((h + 1) * y) ^ 3 * ((c + 1) * z) =
      (h + 1) ^ 5 * (16 * x ^ 2 * y ^ 3 * z) * (c + 1) := by ring
  refine (bestOfCircuitBound_poly_le _ _ S_amp).trans ?_
  calc 16 * (cikkRuns e g h + 1) ^ 2 * (cikkSamples e g h + 2) ^ 3 * (S_amp + 10)
      ≤ 16 * ((h + 1) * 2 ^ (9 * g + 4 * e + 44)) ^ 2 *
          ((h + 1) * 2 ^ (9 * g + 6 * e + 50)) ^ 3 *
          ((c + 1) * 2 ^ (12 * g + 11 * e + 3 * ℓ + 99)) := by gcongr
    _ = (h + 1) ^ 5 * (16 * (2 ^ (9 * g + 4 * e + 44)) ^ 2 *
          (2 ^ (9 * g + 6 * e + 50)) ^ 3 * 2 ^ (12 * g + 11 * e + 3 * ℓ + 99)) * (c + 1) :=
        hmul ..
    _ ≤ (h + 1) ^ 5 * 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) * (c + 1) := by gcongr

/-- A per-seed non-adaptive circuit-size step toward the CIKK learner
[Carmosino, Impagliazzo, Kabanets and Kolokolova, Theorem 5.1, p. 10:19]
[CarmosinoImpagliazzoKabanetsKolokolova2016] in the circuit-learner model of
[Chen et al., Definition 3, p. 12][ChenHiraharaOliveiraPichRajgopalSanthanam2020], not Theorem 5.1
itself. For all `n, ℓ, e, g, h` and `test : BitString (2 ^ ℓ) → Bool`, `cikkLearner n ℓ e g h test`
has a per-seed non-adaptive De Morgan evaluation circuit making
`(h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 59)` queries with size at most
`(h + 1) ^ 5 * 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) * (complexity(test) + 1)`.

Circuit depth, description output, and uniform running time (`IsOraclePPTOn`) are not certified
(open on [#798](https://github.com/cslib-community/cslib-frontier/issues/798) and
[#4634](https://github.com/cslib-community/cslib-frontier/issues/4634)). -/
theorem hasCircuit_cikkLearner_two_pow (n ℓ e g h : ℕ) (test : BitString (2 ^ ℓ) → Bool) :
    (cikkLearner n ℓ e g h test).HasCircuit
      ((h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 59))
      ((h + 1) ^ 5 * 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) *
        (complexity interpretation (single test) + 1)) := by
  rw [cikkLearner_def]
  let hnw := hasCircuit_nwLearner
    (Design.binaryPolynomial (cikkK e g * n + cikkK e g) ℓ) (fun y => !test y)
  let hamp := hasCircuit_ampLearner (s := cikkFixed e g) (m := cikkTrials e g) (K := cikkMasks e g)
    hnw
  let hbest := hasCircuit_bestOf (k := cikkRuns e g h) (t := cikkSamples e g h) hamp
  exact (hbest.pad (cikkQueries_le_two_pow ℓ e g h)).mono
    (cikkCircuitBound_le_two_pow ℓ e g h _ _ (complexity_not_le test))

end Cslib.MachineLearning.UniformLearning
