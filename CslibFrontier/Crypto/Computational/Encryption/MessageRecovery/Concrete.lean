/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.MessageRecovery
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Concrete Bounds and Recovery Attacks for Message Recovery

Quantitative bounds and exact recovery attacks complementing
`CslibFrontier.Crypto.Computational.Encryption.MessageRecovery` ([BonehShoup2023], Section 2.2.3.1,
Attack Game 2.2, Theorem 2.7, pp. 18–20):

* **Explicit winning-probability bounds** (`succProbability_messageRecoveryExperiment_le`,
  `succProbability_messageRecoveryWordExperiment_le`):
  `Pr[W] ≤ MRadv[A, E] + |M|⁻¹` and the word-level variant with `|M| = 2^(msgLen n)`.
* **Exact recovery attacks** (`succProbability_messageRecoveryWordExperiment_of_recovery`,
  `messageRecoveryWordAdvantage_of_recovery`, `advantage_demKeyGameOn_of_recovery`): whenever
  every supported output of `A n ct` equals `m` on supported ciphertexts of `msgLen n`-bit
  messages, `A` wins `messageRecoveryWordExperiment` with probability `1` and achieves both
  message-recovery advantage and `demKeyGameOn` advantage `1 - 2 ^ (-msgLen n)` (yielding
  concrete refutations via `Game.IndistinguishableWithin.not_of_lt`).

## Model notes

Because `messageRecoveryWordExperiment` runs on non-oracle adversaries (`ProbComp`), meaningful
concrete `Game.IndistinguishableWithin`/`Game.SuccWithin` refutations use bounded-description
machine models (#5285) rather than query-only or time-without-size `Within` predicates.
-/

public section

namespace Cslib.Crypto.Encryption

open Cslib.Probability
open scoped NNReal

section ConcreteBoundsAndAttacks

/-- On any finite nonempty message type `M`, message-recovery winning probability is at most
`messageRecoveryAdvantage E sampleKey A + |M|⁻¹`. -/
theorem succProbability_messageRecoveryExperiment_le {K M C : Type} (E : Cipher K M C)
    [Fintype M] [Nonempty M] [DecidableEq M]
    (sampleKey : ProbComp K) (A : C → ProbComp M) :
    Game.succProbability (ProbComp.eval (messageRecoveryExperiment E sampleKey A)) ≤
      messageRecoveryAdvantage E sampleKey A + (Fintype.card M : ℝ≥0)⁻¹ :=
  (NNReal.le_add_nnDist _ _).trans_eq (add_comm _ _)

/-- On `{0, 1}^{msgLen n}`, word-level message-recovery winning probability is at most
`messageRecoveryWordAdvantage msgLen keyLen encryptSym A n + (2 ^ msgLen n)⁻¹`. -/
theorem succProbability_messageRecoveryWordExperiment_le (msgLen keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability
        (ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym A n)) ≤
      messageRecoveryWordAdvantage msgLen keyLen encryptSym A n +
        (2 ^ msgLen n : ℝ≥0)⁻¹ :=
  (NNReal.le_add_nnDist _ _).trans_eq (add_comm _ _)

private theorem eval_messageRecoveryWordExperiment_of_recovery
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → ProbComp (List Bool)) {n : ℕ}
    (hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        ∀ mHat ∈ (ProbComp.eval (A n ct)).support, mHat = m) :
    ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym A n) = PMF.pure true := by
  simp only [messageRecoveryWordExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun m hm => ?_
  have hmLen : m.length = msgLen n :=
    BitString.length_of_mem_support_uniformList (BitString.eval_sampleList (msgLen n) ▸ hm)
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun ct hct => ?_
  refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun mHat hmHat => ?_
  simp [hrec k hk m hmLen ct hct mHat hmHat]

/-- Exact winning probability `1` whenever every supported output of `A n ct` recovers the
`msgLen n`-bit plaintext on supported ciphertexts. -/
theorem succProbability_messageRecoveryWordExperiment_of_recovery
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → ProbComp (List Bool)) {n : ℕ}
    (hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        ∀ mHat ∈ (ProbComp.eval (A n ct)).support, mHat = m) :
    Game.succProbability
      (ProbComp.eval (messageRecoveryWordExperiment msgLen keyLen encryptSym A n)) = 1 := by
  rw [eval_messageRecoveryWordExperiment_of_recovery msgLen keyLen encryptSym A hrec]
  simp [Game.succProbability]

/-- Exact message-recovery advantage `1 - 2 ^ (-msgLen n)` whenever every supported output of
`A n ct` recovers the `msgLen n`-bit plaintext on supported ciphertexts. -/
theorem messageRecoveryWordAdvantage_of_recovery
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → ProbComp (List Bool)) {n : ℕ}
    (hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        ∀ mHat ∈ (ProbComp.eval (A n ct)).support, mHat = m) :
    messageRecoveryWordAdvantage msgLen keyLen encryptSym A n =
      1 - (2 ^ msgLen n : ℝ≥0)⁻¹ := by
  rw [messageRecoveryWordAdvantage,
    succProbability_messageRecoveryWordExperiment_of_recovery msgLen keyLen encryptSym A hrec]
  apply NNReal.eq
  have hle : ((2 ^ msgLen n : ℝ≥0)⁻¹ : ℝ) ≤ 1 := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ msgLen n := one_le_pow₀ (by norm_num)
    simpa using inv_le_one_of_one_le₀ hpow
  push_cast at hle
  rw [NNReal.coe_sub hle, coe_nnDist, NNReal.dist_eq, NNReal.coe_one]
  exact abs_of_nonneg (sub_nonneg.mpr hle)

/-- Exact semantic-security advantage `1 - 2 ^ (-msgLen n)` for the Theorem 2.7 reduction on `A`
whenever every supported output of `A n ct` recovers the `msgLen n`-bit plaintext on supported
ciphertexts (`hrec`). Callers obtain concrete `Game.IndistinguishableWithin` refutations directly
via `Game.IndistinguishableWithin.not_of_lt`. -/
theorem advantage_demKeyGameOn_of_recovery
    (msgLen keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (A : ℕ → List Bool → ProbComp (List Bool)) {n : ℕ}
    (hrec : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        ∀ mHat ∈ (ProbComp.eval (A n ct)).support, mHat = m) :
    Game.advantage
        (ProbComp.eval (demKeyGameOn
          (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
          keyLen encryptSym (messageRecoveryWordToDEMAdversary msgLen A) false n))
        (ProbComp.eval (demKeyGameOn
          (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
          keyLen encryptSym (messageRecoveryWordToDEMAdversary msgLen A) true n)) =
      1 - (2 ^ msgLen n : ℝ≥0)⁻¹ := by
  let A' : ℕ → List Bool → ProbComp (List Bool) := fun m ct => do
    let mHat ← A m ct
    return if mHat.length == msgLen m then mHat else List.replicate (msgLen m) false
  have hA'_len : ∀ m ct mHat,
      mHat ∈ (ProbComp.eval (A' m ct)).support → mHat.length = msgLen m := by
    intro m ct mHat hmHat
    supp_cases hmHat [A'] with ⟨raw, -, rfl⟩
    split_ifs with hlen
    · exact beq_iff_eq.mp hlen
    · simp
  have hrec' : ∀ k ∈ (ProbComp.eval (BitString.sampleList (keyLen n))).support,
      ∀ m, m.length = msgLen n → ∀ ct ∈ (ProbComp.eval (encryptSym n k m)).support,
        ∀ mHat ∈ (ProbComp.eval (A' n ct)).support, mHat = m := by
    intro k hk m hm ct hct mHat hmHat
    supp_cases hmHat [A'] with ⟨raw, hraw, rfl⟩
    obtain rfl := hrec k hk m hm ct hct raw hraw
    simp [hm]
  have hgame : ∀ bit : Bool,
      ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym (messageRecoveryWordToDEMAdversary msgLen A) bit n) =
      ProbComp.eval (demKeyGameOn
        (fun n _ m₀ m₁ => m₀.length == msgLen n && m₁.length == msgLen n)
        keyLen encryptSym (messageRecoveryWordToDEMAdversary msgLen A') bit n) := by
    intro bit
    simp only [demKeyGameOn, messageRecoveryWordToDEMAdversary, messageRecoveryReduction,
      ProbComp.eval_bind, ProbComp.eval_pure, Bool.and_eq_true,
      beq_iff_eq, PMF.bind_bind, PMF.pure_bind, A']
    refine Probability.PMF.bind_congr_on_support _ _ _ fun k hk => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun m₀ hm₀ => ?_
    refine Probability.PMF.bind_congr_on_support _ _ _ fun m₁ hm₁ => ?_
    have hm₀Len : m₀.length = msgLen n :=
      BitString.length_of_mem_support_uniformList (BitString.eval_sampleList (msgLen n) ▸ hm₀)
    have hm₁Len : m₁.length = msgLen n :=
      BitString.length_of_mem_support_uniformList (BitString.eval_sampleList (msgLen n) ▸ hm₁)
    simp only [hm₀Len, hm₁Len, and_self, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.bind_bind, PMF.pure_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
    have hselLen : (if bit = true then m₁ else m₀).length = msgLen n := by
      cases bit <;> simp [hm₀Len, hm₁Len]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun mHat hmHat => ?_
    have hmEq := hrec k hk (if bit = true then m₁ else m₀) hselLen ct hct mHat hmHat
    simp [hmEq, hselLen]
  rw [hgame false, hgame true, ← messageRecoveryWordAdvantage_eq_demKeyGameOn msgLen keyLen
    encryptSym A' hA'_len n]
  exact messageRecoveryWordAdvantage_of_recovery msgLen keyLen encryptSym A' hrec'

end ConcreteBoundsAndAttacks

end Cslib.Crypto.Encryption
