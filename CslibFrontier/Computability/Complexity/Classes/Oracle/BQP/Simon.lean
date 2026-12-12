/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SimonStep
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Classical
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Counting
import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.SimonCircuit
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Diagonal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Oracle
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Foundations.Data.Polynomial.Countable

/-!
# Simon's relativized quantum advantage (`BPP^B ⊂ BQP^B`)

Simon [Simon1997] proved that quantum computers solve hidden period finding over `{0, 1}^n` in
polynomial time relative to an oracle, whereas every bounded-error classical randomized algorithm
requires `Ω(2^{n/2})` queries, yielding an oracle `B` relative to which `BPP^B ⊂ BQP^B`
(`Cslib.Complexity.exists_BPPWithOracle_ssubset_BQPWithOracle`). Paired with the `TQBF` collapse
`BPP^TQBF = BQP^TQBF` (`Cslib.Complexity.exists_BPPWithOracle_eq_BQPWithOracle`), no relativizing
argument can resolve whether `BPP = BQP` (`Cslib.Complexity.simon_relativization_barrier`).

**Proof outline.** We enumerate all clocked classical probabilistic oracle candidates
`(k, m, machine, c, d, p)`. At stage `s`, we choose an input length `n ≥ 1` above the previous
cutoff so that `(fuel n)² < 2^n`, where `fuel n` is the candidate's step bound on `1^n` with
`R = p(n)` random bits. Fixing oracle answers at all word lengths `≠ 2 * n` (using the identity
permutation `id`, which satisfies `SimonPromise id 0`, at intermediate non-stage lengths), each
coin string `r : Fin R → Bool` induces a deterministic `DecisionTree (Fin N) Bool` of depth at most
`fuel n` over the `N = 2^n · n` bits of the length-`2 * n` Simon slice. Averaging uniformly over
`r` gives a `RandomizedDecisionTree (Fin N) Bool` of depth `≤ fuel n`. Since `(fuel n)² < 2^n`,
`Cslib.QueryComplexity.simon_two_pow_le_depth_sq` produces a promise table `(X₀, s₀)` on which the
candidate errs with probability strictly greater than `1 / 3`. Planting `X₀` at word length `2 * n`
maintains `IsSimonOracle B` across all `n ≥ 1` (`simonLanguage B ∈ BQP^B` by
`Cslib.Complexity.simonLanguage_mem_BQPWithOracle`) while ensuring `simonLanguage B ∉ BPP^B`.

**Source mapping and model.** Simon [Simon1997] formulates his separation on oracle quantum Turing
machines querying `n`-bit values `f(a) ∈ {0, 1}^n`. Here both the quantum upper bound
(`SimonCircuit.lean`, instantiating `Cslib.Quantum.simonAlg_spec`) and the classical randomized
lower bound (`Cslib.QueryComplexity.simon_two_pow_le_depth_sq`, following [de Wolf][deWolf2019])
use `10*`-delimited bit-queries on the total decision language `Cslib.Complexity.simonLanguage B`:
`n (n + 2)` quantum bit-queries on `Cslib.Complexity.BQPWithOracle`'s uniform fixed-gate circuits
against `2^{n/2}` classical randomized bit-queries on `BPPWithOracle`.

## Main results

* `Cslib.Complexity.exists_isSimonOracle_simonLanguage_notMem_BPPWithOracle`: some Simon promise
  oracle `B` satisfies `simonLanguage B ∉ BPPWithOracle B encBits`.
* `Cslib.Complexity.exists_BPPWithOracle_ssubset_BQPWithOracle`: `∃ B, BPP^B ⊂ BQP^B`.
* `Cslib.Complexity.exists_PWithOracle_ssubset_BQPWithOracle`: `∃ B, P^B ⊂ BQP^B`.
* `Cslib.Complexity.simon_relativization_barrier`: two-sided relativization barrier for `BPP` vs
  `BQP`.

## References

* [D. R. Simon, *On the Power of Quantum Computation*][Simon1997]
* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open Finset Convexity _root_.Turing _root_.Turing.MultiTapeTM

/-! ### Compiling a clocked oracle machine into a randomized decision tree on a Simon slice -/

private noncomputable def uniformSimplex (R : ℕ) : StdSimplex ℝ (Fin R → Bool) where
  weights := Finsupp.equivFunOnFinite.symm fun _ => ((2 : ℝ) ^ R)⁻¹
  nonneg _ := by change 0 ≤ ((2 : ℝ) ^ R)⁻¹; positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [Fintype.card_bool]

private noncomputable def decodeSimonQuery {N n : ℕ} (E : Fin N ≃ (Fin n → Bool) × Fin n)
    (w : List Bool) : Option (Fin N) :=
  Function.extend (fun i : Fin N => simonQueryWord (E i).1 (E i).2) some (fun _ => none) w

private theorem decodeSimonQuery_simonQueryWord {N n : ℕ} (E : Fin N ≃ (Fin n → Bool) × Fin n)
    (i : Fin N) : decodeSimonQuery E (simonQueryWord (E i).1 (E i).2) = some i := by
  have hinj : Function.Injective (fun j : Fin N => simonQueryWord (E j).1 (E j).2) := by
    intro j₁ j₂ h
    obtain ⟨h₁, h₂⟩ := simonQueryWord_inj.mp h
    exact E.injective (Prod.ext h₁ h₂)
  exact hinj.extend_apply some (fun _ => none) i

private theorem decodeSimonQuery_eq_none {N n : ℕ} (E : Fin N ≃ (Fin n → Bool) × Fin n)
    {w : List Bool} (hnot : ∀ i : Fin N, simonQueryWord (E i).1 (E i).2 ≠ w) :
    decodeSimonQuery E w = none :=
  Function.extend_apply' some (fun _ => none) w fun ⟨i, hi⟩ => hnot i hi

private noncomputable def compilePTM {km m N n : ℕ}
    (machine : MultiTapePTM km Bool (Fin m) Unit)
    (E : Fin N ≃ (Fin n → Bool) × Fin n) (base : List Bool → Bool) :
    ℕ → MultiTapeMachine.FiniteConfig km Bool (Fin m) Unit → DecisionTree (Fin N) Bool
  | 0, cfg => .leaf (cfg.tapes.output.headD false)
  | rem + 1, cfg =>
    if (machine.pendingQuery cfg).isSome then
      let w := machine.pendingRequest cfg
      match decodeSimonQuery E w with
      | some i =>
        .node i
          (compilePTM machine E base rem (machine.receiveBit (cfg, false)))
          (compilePTM machine E base rem (machine.receiveBit (cfg, true)))
      | none =>
        compilePTM machine E base rem (machine.receiveBit (cfg, base w))
    else
      compilePTM machine E base rem (machine.localStep cfg)

private theorem depth_compilePTM_le {km m N n : ℕ}
    (machine : MultiTapePTM km Bool (Fin m) Unit)
    (E : Fin N ≃ (Fin n → Bool) × Fin n) (base : List Bool → Bool)
    (rem : ℕ) (cfg : MultiTapeMachine.FiniteConfig km Bool (Fin m) Unit) :
    (compilePTM machine E base rem cfg).depth ≤ rem := by
  induction rem generalizing cfg with
  | zero => simp [compilePTM]
  | succ rem ih =>
    unfold compilePTM
    split_ifs
    · dsimp only
      cases decodeSimonQuery E (machine.pendingRequest cfg) with
      | none => exact (ih _).trans (Nat.le_succ _)
      | some i =>
        simp only [DecisionTree.depth_node]
        have h₀ := ih (machine.receiveBit (cfg, false))
        have h₁ := ih (machine.receiveBit (cfg, true))
        omega
    · exact (ih _).trans (Nat.le_succ _)

open Classical in
private theorem eval_compilePTM_eq {km m N n L : ℕ}
    (machine : MultiTapePTM km Bool (Fin m) Unit)
    (E : Fin N ≃ (Fin n → Bool) × Fin n) (base : List Bool → Bool)
    {B : Set (List Bool)} {X : Fin N → Bool}
    (hB_on : ∀ i : Fin N, decide (simonQueryWord (E i).1 (E i).2 ∈ B) = X i)
    (hB_off : ∀ w : List Bool, w.length ≤ L →
      (∀ i : Fin N, simonQueryWord (E i).1 (E i).2 ≠ w) → decide (w ∈ B) = base w) :
    ∀ (rem steps inpLen : ℕ) (cfg : MultiTapeMachine.FiniteConfig km Bool (Fin m) Unit),
      steps + rem ≤ L + 1 →
      MultiTapeMachine.FiniteConfig.SpaceBound inpLen steps 1 cfg →
      (compilePTM machine E base rem cfg).eval X =
        ((machine.answerStep (languageOracle B))^[rem] cfg).tapes.output.headD false := by
  intro rem
  induction rem with
  | zero => simp [compilePTM]
  | succ rem ih =>
    intro steps inpLen cfg hbound hsp
    have hstep_sp : ∀ b : Bool,
        MultiTapeMachine.FiniteConfig.SpaceBound inpLen (steps + 1) 1
          (machine.answerStep (fun _ => [b]) cfg) :=
      fun b => machine.spaceBound_answerStep (fun _ => b) hsp
    have hreq_le : (machine.pendingRequest cfg).length ≤ L :=
      (machine.length_pendingRequest_le hsp).trans (by omega)
    have hans : machine.answerStep (languageOracle B) cfg =
        if (machine.pendingQuery cfg).isSome then
          machine.receiveBit (cfg, decide (machine.pendingRequest cfg ∈ B))
        else machine.localStep cfg :=
      machine.answerStep_bit (fun w => decide (w ∈ B)) cfg
    rw [Function.iterate_succ_apply, hans]
    unfold compilePTM
    by_cases hq : (machine.pendingQuery cfg).isSome = true
    · simp only [hq, ↓reduceIte]
      set w := machine.pendingRequest cfg
      have hrec_sp : ∀ b : Bool,
          MultiTapeMachine.FiniteConfig.SpaceBound inpLen (steps + 1) 1
            (machine.receiveBit (cfg, b)) := fun b => by
        have hs := hstep_sp b
        rw [machine.answerStep_bit (fun _ => b)] at hs
        simpa only [hq, ↓reduceIte] using hs
      by_cases hex : ∃ i : Fin N, simonQueryWord (E i).1 (E i).2 = w
      · obtain ⟨i, hi_eq⟩ := hex
        have hdec : decodeSimonQuery E w = some i :=
          hi_eq ▸ decodeSimonQuery_simonQueryWord E i
        rw [hdec, DecisionTree.eval_node]
        have hbit : decide (w ∈ B) = X i := hi_eq ▸ hB_on i
        rw [hbit]
        cases hXi : X i
        · simpa [hXi] using ih (steps + 1) inpLen _ (by omega) (hrec_sp false)
        · simpa [hXi] using ih (steps + 1) inpLen _ (by omega) (hrec_sp true)
      · rw [decodeSimonQuery_eq_none E (forall_not_of_not_exists hex),
          hB_off w hreq_le (forall_not_of_not_exists hex)]
        exact ih (steps + 1) inpLen _ (by omega) (hrec_sp (base w))
    · rw [Bool.not_eq_true] at hq
      simp only [hq, Bool.false_eq_true, ↓reduceIte]
      have hloc_sp : MultiTapeMachine.FiniteConfig.SpaceBound inpLen (steps + 1) 1
          (machine.localStep cfg) := by
        have hs := hstep_sp false
        rw [machine.answerStep_bit (fun _ => false)] at hs
        simpa only [hq, Bool.false_eq_true, ↓reduceIte] using hs
      exact ih (steps + 1) inpLen _ (by omega) hloc_sp

/-! ### Stage diagonalization against all `BPPWithOracle` machines -/

private abbrev BPPCandidate : Type :=
  Σ k m : ℕ, MultiTapePTM k Bool (Fin m) Unit × ℕ × ℕ × Polynomial ℕ

private abbrev SimonBlock (k : ℕ) : Type :=
  { f : (Fin k → Bool) → Fin k → Bool // ∃ s : Fin k → Bool, QueryComplexity.SimonPromise f s }

private def simonEmptyBlock (k : ℕ) : SimonBlock k :=
  ⟨id, 0, (QueryComplexity.simonPromise_zero_iff id).mpr Function.injective_id⟩

private def simonOracleOf (b : ∀ k, SimonBlock k) : Set (List Bool) :=
  { w | ∃ (k : ℕ) (a : Fin k → Bool) (j : Fin k), (b k).val a j = true ∧ w = simonQueryWord a j }

private theorem oracleSimonFun_eq_iff {B : Set (List Bool)} {k : ℕ}
    {a : Fin k → Bool} {j : Fin k} {b : Bool} :
    oracleSimonFun B k a j = b ↔ (simonQueryWord a j ∈ B ↔ b = true) := by
  open Classical in
  dsimp only [oracleSimonFun]
  rw [Bool.eq_iff_iff, decide_eq_true_eq]

private theorem oracleSimonFun_simonOracleOf (b : ∀ k, SimonBlock k) (k : ℕ) :
    oracleSimonFun (simonOracleOf b) k = (b k).val := by
  funext a j
  rw [oracleSimonFun_eq_iff]
  refine ⟨fun ⟨k', a', j', hval, heq⟩ => ?_, fun h => ⟨k, a, j, h, rfl⟩⟩
  have hkk' : k = k' := by
    have h1 := length_simonQueryWord a j
    have h2 := length_simonQueryWord a' j'
    rw [heq] at h1
    omega
  subst hkk'
  obtain ⟨rfl, rfl⟩ := simonQueryWord_inj.mp heq
  exact hval

/-- A uniform-coin randomized decision tree whose error probability on `X₀` exceeds `1 / 3`
violates `BoundedErrorAt` for the induced verifier `V_B` on `1^n`. -/
private theorem not_boundedErrorAt_of_uniform_errorProb_gt {N n : ℕ}
    (p : Polynomial ℕ) (treeOfCoin : (Fin (p.eval n) → Bool) → DecisionTree (Fin N) Bool)
    (F_tot : (Fin N → Bool) → Bool) (X₀ : Fin N → Bool)
    (V_B : List Bool × List Bool → Bool) (B : Set (List Bool)) (b : Bool)
    (hV_coin : ∀ r, V_B (List.replicate n true, List.ofFn r) = (treeOfCoin r).eval X₀)
    (hF_val : F_tot X₀ = b)
    (hmem_iff : List.replicate n true ∈ simonLanguage B ↔ b = true)
    (herr_gt : 1 / 3 <
      RandomizedDecisionTree.errorProb ((uniformSimplex (p.eval n)).map treeOfCoin) F_tot X₀) :
    ¬((List.replicate n true ∈ simonLanguage B →
        BoundedErrorAt encBits p V_B (List.replicate n true) true) ∧
      (List.replicate n true ∉ simonLanguage B →
        BoundedErrorAt encBits p V_B (List.replicate n true) false)) := by
  intro hdec
  let R := p.eval n
  let μ : RandomizedDecisionTree (Fin N) Bool := (uniformSimplex R).map treeOfCoin
  change 1 / 3 < μ.errorProb F_tot X₀ at herr_gt
  have herr_sum :
      μ.errorProb F_tot X₀ =
        ∑ r : Fin R → Bool, ((2 : ℝ) ^ R)⁻¹ *
          if (treeOfCoin r).eval X₀ = F_tot X₀ then 0 else 1 := by
    rw [RandomizedDecisionTree.errorProb_eq_sum, StdSimplex.weights_map,
      Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _,
      Finsupp.sum_fintype _ _ fun _ => zero_mul _]
    rfl
  set acc : ℕ := acceptCount V_B (List.replicate n true) R
  have hacc_card :
      acc = (Finset.univ.filter fun r : Fin R → Bool => (treeOfCoin r).eval X₀ = true).card := by
    dsimp only [acc, acceptCount]
    congr 1
    ext r
    simp [hV_coin]
  have hpos2R : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
  cases b
  · have hnotMem : List.replicate n true ∉ simonLanguage B := by simp [hmem_iff]
    have herr_acc : μ.errorProb F_tot X₀ = ((2 : ℝ) ^ R)⁻¹ * (acc : ℝ) := by
      rw [herr_sum, hF_val, ← Finset.mul_sum, hacc_card, Finset.card_filter, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      cases (treeOfCoin r).eval X₀ <;> simp
    rw [herr_acc] at herr_gt
    have hlt_real : (2 : ℝ) ^ R < 3 * (acc : ℝ) := by
      have := mul_lt_mul_of_pos_left herr_gt (mul_pos (by norm_num : (0 : ℝ) < 3) hpos2R)
      field_simp at this
      linarith
    have hlt_nat : 2 ^ R < 3 * acc := by exact_mod_cast hlt_real
    have hfalse := boundedErrorAt_false_iff.mp (hdec.2 hnotMem)
    simp only [encBits_apply, List.length_replicate] at hfalse
    exact absurd hlt_nat (not_lt.mpr hfalse)
  · have hMem : List.replicate n true ∈ simonLanguage B := hmem_iff.mpr rfl
    have hsum_compl :
        (∑ r : Fin R → Bool, if (treeOfCoin r).eval X₀ = true then (0 : ℝ) else 1) + (acc : ℝ) =
          (2 : ℝ) ^ R := by
      rw [hacc_card, Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
      have hpt (r : Fin R → Bool) :
          (if (treeOfCoin r).eval X₀ = true then (0 : ℝ) else 1) +
            ((if (treeOfCoin r).eval X₀ = true then (1 : ℕ) else 0 : ℕ) : ℝ) = 1 := by
        cases (treeOfCoin r).eval X₀ <;> norm_num
      rw [Finset.sum_congr rfl fun r _ => hpt r]
      simp [Fintype.card_bool]
    have herr_acc : μ.errorProb F_tot X₀ = 1 - ((2 : ℝ) ^ R)⁻¹ * (acc : ℝ) := by
      rw [herr_sum, hF_val, ← Finset.mul_sum]
      have : (∑ r : Fin R → Bool, if (treeOfCoin r).eval X₀ = true then (0 : ℝ) else 1) =
          (2 : ℝ) ^ R - (acc : ℝ) := by linarith
      rw [this, mul_sub, inv_mul_cancel₀ hpos2R.ne']
    rw [herr_acc] at herr_gt
    have hlt_real : 3 * (acc : ℝ) < 2 * (2 : ℝ) ^ R := by
      have : ((2 : ℝ) ^ R)⁻¹ * (acc : ℝ) < 2 / 3 := by linarith
      have := mul_lt_mul_of_pos_left this (mul_pos (by norm_num : (0 : ℝ) < 3) hpos2R)
      field_simp at this
      linarith
    have hlt_nat : 3 * acc < 2 * 2 ^ R := by exact_mod_cast hlt_real
    have htrue := boundedErrorAt_true_iff.mp (hdec.1 hMem)
    simp only [encBits_apply, List.length_replicate] at htrue
    exact absurd hlt_nat (not_lt.mpr htrue)

private theorem simon_bpp_stage (cand : BPPCandidate) (b : ∀ k, SimonBlock k) (m : ℕ)
    (hbm : ∀ k, m < k → b k = simonEmptyBlock k) :
    ∃ (m' : ℕ) (b' : ∀ k, SimonBlock k),
      (∀ k, m' < k → b' k = simonEmptyBlock k) ∧
      (∀ k ≤ m, b' k = b k) ∧
      ∀ bl : ∀ k, SimonBlock k, (∀ k ≤ m', bl k = b' k) →
        ∃ n,
          ¬let ⟨_, _, machine, c, d, p⟩ := cand
            let B := simonOracleOf bl
            let V : List Bool × List Bool → Bool := fun xr =>
              let inp := encProd encBits encBits xr
              ((machine.answerStep (languageOracle B))^[c * (inp.length + 1) ^ d]
                (MultiTapeMachine.FiniteConfig.init machine.initial inp)).tapes.output.headD false
            let x := List.replicate n true
            (x ∈ simonLanguage B → BoundedErrorAt encBits p V x true) ∧
            (x ∉ simonLanguage B → BoundedErrorAt encBits p V x false) := by
  classical
  rcases cand with ⟨km, m_st, machine, c, d, p⟩
  let fuel (n : ℕ) : ℕ := c * (2 * n + 1 + p.eval n + 1) ^ d
  have hfuel_sq_poly : PolynomiallyBounded (fun n => fuel n ^ 2) := by
    have hp_poly : PolynomiallyBounded (fun n => p.eval n) := by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ => simpa only [Polynomial.eval_add] using ih₁.add ih₂
      | monomial k a =>
        simpa only [Polynomial.eval_monomial] using
          (PolynomiallyBounded.const a).mul (PolynomiallyBounded.id.pow k)
    dsimp only [fuel]
    fun_prop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hfuel_sq_poly.eventually_lt_two_pow
  set n := max N₀ (m + 1)
  have hn_pos : 1 ≤ n := by omega
  have hfuel_lt : fuel n ^ 2 < 2 ^ n := hN₀ n (le_max_left _ _)
  set m' := max n (fuel n)
  let base : List Bool → Bool := fun w => decide (w ∈ simonOracleOf b)
  let N := Fintype.card ((Fin n → Bool) × Fin n)
  let E : Fin N ≃ (Fin n → Bool) × Fin n := (Fintype.equivFin _).symm
  let R := p.eval n
  let inp (r : Fin R → Bool) : List Bool :=
    encProd encBits encBits (List.replicate n true, List.ofFn r)
  let treeOfCoin (r : Fin R → Bool) : DecisionTree (Fin N) Bool :=
    compilePTM machine E base (fuel n) (MultiTapeMachine.FiniteConfig.init machine.initial (inp r))
  let μ : RandomizedDecisionTree (Fin N) Bool := (uniformSimplex R).map treeOfCoin
  have hμ_depth : μ.depth ≤ fuel n := by
    rw [RandomizedDecisionTree.depth_le_iff]
    intro t ht
    obtain ⟨r, -, rfl⟩ := StdSimplex.exists_of_mem_support_map ht
    exact depth_compilePTM_le machine E base (fuel n) _
  let F_tot : (Fin N → Bool) → Bool := fun X =>
    decide (¬Function.Injective (QueryComplexity.simonFun E X))
  have hF_tot : ∀ X s, QueryComplexity.SimonPromise (QueryComplexity.simonFun E X) s →
      F_tot X = decide (s ≠ 0) := fun X s hX =>
    decide_eq_decide.mpr (not_injective_iff_ne_zero_of_simonPromise hX)
  have hnot_all : ¬∀ X s, QueryComplexity.SimonPromise (QueryComplexity.simonFun E X) s →
      μ.errorProb F_tot X ≤ 1 / 3 := fun hall => by
    have hlow := QueryComplexity.simon_two_pow_le_depth_sq E μ F_tot hF_tot hall hn_pos
    have hsq : μ.depth ^ 2 ≤ fuel n ^ 2 := Nat.pow_le_pow_left hμ_depth 2
    omega
  push Not at hnot_all
  obtain ⟨X₀, s₀, hX₀_prom, herr_gt⟩ := hnot_all
  let b' := Function.update b n ⟨QueryComplexity.simonFun E X₀, s₀, hX₀_prom⟩
  refine ⟨m', b',
    fun k hk => (Function.update_of_ne (by omega) _ _).trans (hbm k (by omega)),
    fun k hk => Function.update_of_ne (by omega) _ _,
    fun bl hbl => ⟨n, ?_⟩⟩
  set B := simonOracleOf bl
  have hB_on_n : oracleSimonFun B n = QueryComplexity.simonFun E X₀ := by
    rw [oracleSimonFun_simonOracleOf, hbl n (le_max_left _ _)]
    simp [b']
  have hB_on (i : Fin N) : decide (simonQueryWord (E i).1 (E i).2 ∈ B) = X₀ i := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    refine oracleSimonFun_eq_iff.mp ?_
    rw [hB_on_n, QueryComplexity.simonFun, Equiv.symm_apply_apply]
  have hB_off (w : List Bool) (hw : w.length ≤ fuel n)
      (hnot : ∀ i : Fin N, simonQueryWord (E i).1 (E i).2 ≠ w) :
      decide (w ∈ B) = base w := by
    refine decide_eq_decide.mpr (exists_congr fun k => exists_congr fun a =>
      exists_congr fun j => and_congr_left fun heq => ?_)
    have hkle : k ≤ m' := by
      have := length_simonQueryWord a j
      rw [← heq] at this
      omega
    have hkne : k ≠ n := by
      rintro rfl
      exact hnot (E.symm (a, j)) (by simpa using heq.symm)
    rw [hbl k hkle, show b' k = b k from Function.update_of_ne hkne _ _]
  have hV_coin (r : Fin R → Bool) :
      ((machine.answerStep (languageOracle B))^[c * ((inp r).length + 1) ^ d]
        (MultiTapeMachine.FiniteConfig.init machine.initial (inp r))).tapes.output.headD false =
        (treeOfCoin r).eval X₀ := by
    rw [show c * ((inp r).length + 1) ^ d = fuel n by simp [inp, length_delimit, fuel, R]]
    exact (eval_compilePTM_eq machine E base hB_on hB_off (fuel n) 0 (inp r).length _ (by omega)
      (MultiTapeMachine.FiniteConfig.spaceBound_init _ _ 1)).symm
  have h1n_mem_iff : List.replicate n true ∈ simonLanguage B ↔ decide (s₀ ≠ 0) = true := by
    rw [simonLanguage, Set.mem_ofPred_eq, List.length_replicate, hB_on_n, decide_eq_true_eq]
    simp only [List.mem_replicate, ne_eq, and_imp, forall_eq_apply_imp_iff, implies_true,
      hn_pos, true_and]
    exact not_injective_iff_ne_zero_of_simonPromise hX₀_prom
  exact not_boundedErrorAt_of_uniform_errorProb_gt p treeOfCoin F_tot X₀ _ B (decide (s₀ ≠ 0))
    hV_coin (hF_tot X₀ s₀ hX₀_prom) h1n_mem_iff herr_gt

/-- **Core Simon separation**: there exists a Simon promise oracle `B` whose unary decision
language `simonLanguage B` is not in `BPPWithOracle B encBits` [Simon][Simon1997]. -/
theorem exists_isSimonOracle_simonLanguage_notMem_BPPWithOracle :
    ∃ B : Set (List Bool), IsSimonOracle B ∧ simonLanguage B ∉ BPPWithOracle B encBits := by
  obtain ⟨b, hb⟩ := exists_forall_of_blocks (Block := SimonBlock) simonEmptyBlock _ simon_bpp_stage
  let B : Set (List Bool) := simonOracleOf b
  have hB_simon : IsSimonOracle B := fun k _ => by
    rw [oracleSimonFun_simonOracleOf]
    exact (b k).property
  refine ⟨B, hB_simon, fun ⟨p, V, ⟨program, hcert, hprog⟩, hdec⟩ => ?_⟩
  obtain ⟨km, m_st, machine, c, d, hrun⟩ := hcert.exists_fin_run_pure_false
  obtain ⟨n, hdefeat⟩ := hb ⟨km, m_st, machine, c, d, p⟩
  apply hdefeat
  have hV_eq : (fun xr : List Bool × List Bool =>
      ((machine.answerStep (languageOracle B))^[
        c * ((encProd encBits encBits xr).length + 1) ^ d]
        (MultiTapeMachine.FiniteConfig.init machine.initial
          (encProd encBits encBits xr))).tapes.output.headD false) = V := funext fun xr => by
    rw [← machine.interpret_run_pure_false, hrun xr (languageOracle B), hprog xr]
    simp
  have hx := hdec (List.replicate n true)
  exact ⟨fun hm => hV_eq.symm ▸ hx.1 hm, fun hnm => hV_eq.symm ▸ hx.2 hnm⟩

/-! ### Relativized quantum advantage and two-sided barrier -/

/-- **Simon's Relativized Quantum Advantage (`BPP^B ⊂ BQP^B`)** [Simon][Simon1997]: combining
`BPP^B ⊆ BQP^B` with Simon's oracle separation gives a strict inclusion. -/
theorem exists_BPPWithOracle_ssubset_BQPWithOracle :
    ∃ B : Set (List Bool), BPPWithOracle B encBits ⊂ BQPWithOracle B encBits := by
  obtain ⟨B, hB, hnot⟩ := exists_isSimonOracle_simonLanguage_notMem_BPPWithOracle
  exact ⟨B, BPPWithOracle_subset_BQPWithOracle B encBits,
    fun hsub => hnot (hsub (simonLanguage_mem_BQPWithOracle hB))⟩

/-- **Strict relativized separation `P^B ⊂ BQP^B`** [Bernstein and Vazirani][BernsteinVazirani1997],
[Simon][Simon1997]. -/
theorem exists_PWithOracle_ssubset_BQPWithOracle :
    ∃ B : Set (List Bool), PWithOracle B encBits ⊂ BQPWithOracle B encBits := by
  obtain ⟨B, _, hnot⟩ := exists_BPPWithOracle_ssubset_BQPWithOracle
  exact ⟨B, PWithOracle_subset_BQPWithOracle B encBits,
    fun hsub => hnot (hsub.trans (PWithOracle_subset_BPPWithOracle B encBits))⟩

/-- **The Relativization Barrier for `BPP` versus `BQP`** [Simon][Simon1997]: some oracle collapses
`BPP` and `BQP` (`TQBF`), while another strictly separates `BPP^B ⊂ BQP^B`. -/
theorem simon_relativization_barrier :
    (∃ A : Set (List Bool), BPPWithOracle A encBits = BQPWithOracle A encBits) ∧
      ∃ B : Set (List Bool), BPPWithOracle B encBits ⊂ BQPWithOracle B encBits :=
  ⟨exists_BPPWithOracle_eq_BQPWithOracle, exists_BPPWithOracle_ssubset_BQPWithOracle⟩

end Cslib.Complexity
