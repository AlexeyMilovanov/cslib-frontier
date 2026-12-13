/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PedersenCommitment
public import CslibFrontier.Crypto.Computational.PedersenCommitment.ProbComp
public import CslibFrontier.Crypto.Game.Concrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete hiding bounds, hiding sharpness, and converse binding reduction for Pedersen commitments

Concrete `Game.IndistinguishableWithin` bounds, matching statistical-hiding sharpness attacks, and
the converse discrete-logarithm-to-binding reduction for Pedersen commitments over a
`PrimeOrderGroupFamily` (`CslibFrontier.Crypto.Computational.PedersenCommitment` and
`CslibFrontier.Crypto.Computational.PedersenCommitment.ProbComp`, `#4088`):

* **Statistical hiding bounds (`Game.IndistinguishableWithin`)**:
  `indistinguishableWithin_pedersenHidingForKey` (`2 / 2 ^ n` at any fixed non-identity key
  `h ≠ 0`) and `indistinguishableWithin_pedersenHidingGame` (`1 / m n + 4 / 2 ^ n` when every
  group supported by `setup n` has order at least `m n > 0`), quantified over arbitrary
  `{Resource : Type*} (Within : ℕ → Resource → Encryption.WordAdversary → Prop)`. Both commitments
  and keys use bounded fair-coin sampling (`pedersenScheme`, `pedersenKeyDistProb`).
* **Hiding sharpness and `1 / m` tightness (`pedersenZeroKeyHidingAdversary`)**:
  a uniform strict-PPT `Encryption.WordAdversary` (`isPPT_pedersenZeroKeyHidingAdversary`) that
  achieves distinguishing advantage `1` at key `h = 0` even under fair-coin commitment sampling
  (`advantage_pedersenHidingForKey_zero_eq_one`, proving `h ≠ 0` is sharp), and advantage at least
  `(M : ℝ≥0)⁻¹ - 4 / 2 ^ n` in `pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)` whenever
  every supported group has order at most `M` (`inv_sub_le_advantage_pedersenHidingGame`, proving
  the `1 / m` key-zero term is tight).
* **Converse word-level binding reduction (`pedersenEquivocatorOfDL`)**:
  paired with `pedersenToDLAdversary`, maps any discrete-logarithm solver into a Pedersen binding
  adversary preserving uniform strict PPT whenever the group description decoder is polynomial-time
  (`isPPTOn_pedersenEquivocatorOfDL`), witnessing word-level concrete equivalence under
  `pedersenKeyDistProb`: `discreteLogGame` success probability is at most `bindingGame` success
  probability plus `(m : ℝ≥0)⁻¹ + 1 / 2 ^ n`
  (`succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenZeroKeyHidingAdversary`: uniform strict-PPT
  zero-key hiding distinguisher testing `c ≠ dropDelimited state` for challenge `(0, 1)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenEquivocatorOfDL`: word-level discrete-logarithm to
  Pedersen binding adversary outputting `(h, (0, 1), (α mod q, 0))`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingForKey`,
  `Cslib.Crypto.PrimeOrderGroupFamily.indistinguishableWithin_pedersenHidingGame`:
  generalized unconditional concrete statistical hiding bounds under bounded fair-coin sampling.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_pedersenZeroKeyHidingAdversary`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_pedersenHidingForKey_zero_eq_one`,
  `Cslib.Crypto.PrimeOrderGroupFamily.inv_sub_le_advantage_pedersenHidingGame`:
  strict-PPT hiding attack breaking `h = 0` with advantage `1` and matching `(M : ℝ≥0)⁻¹` game
  advantage.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_pedersenEquivocatorOfDL`,
  `PrimeOrderGroupFamily.succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add`:
  strict-PPT preservation and converse `discreteLogGame ≤ bindingGame + 1 / m + 1 / 2 ^ n`
  reduction under fair-coin key sampling `pedersenKeyDistProb`.

## References

* [T. P. Pedersen, *Non-Interactive and Information-Theoretic Secure Verifiable Secret
  Sharing*][Pedersen1991], Section 3, Theorem 3.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.6.1 (Theorem 10.4, pp. 414–415) and Exercise 20.5.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Encryption

variable (F : PrimeOrderGroupFamily)

/-! ### Statistical hiding: unconditional concrete `Game.IndistinguishableWithin` -/

/-- **Concrete `2 / 2 ^ n` hiding at a fixed non-identity key under `pedersenScheme.hidingForKey`**:
when commitment randomness uses bounded fair-coin sampling (`pedersenCommitProb`), every
(even computationally unbounded) adversary satisfying `Within` has advantage at most `2 / 2 ^ n`. -/
theorem indistinguishableWithin_pedersenHidingForKey
    {Resource : Type*} (Within : ℕ → Resource → Encryption.WordAdversary → Prop)
    (d : F.Desc) {h : F.Carrier d} (hh : h ≠ 0) :
    Game.IndistinguishableWithin
      (fun adversary n => F.pedersenScheme.hidingForKey ⟨d, h⟩ adversary false n)
      (fun adversary n => F.pedersenScheme.hidingForKey ⟨d, h⟩ adversary true n)
      Within (fun n _ => 2 / 2 ^ n) :=
  fun n _ adversary _ => F.advantage_pedersenHidingForKey_le_of_ne_zero d hh adversary n

/-- **Concrete `1 / m + 4 / 2 ^ n` hiding bound for `pedersenScheme.hidingGame`**: when both key
generation and commitment randomness use bounded fair-coin sampling, every (even computationally
unbounded) adversary satisfying `Within` has advantage at most `1 / m n + 4 / 2 ^ n`. -/
theorem indistinguishableWithin_pedersenHidingGame
    {Resource : Type*} (Within : ℕ → Resource → Encryption.WordAdversary → Prop)
    (setup : ℕ → PMF F.Desc) {m : ℕ → ℕ}
    (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d) :
    Game.IndistinguishableWithin
      (fun adversary n =>
        F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary false n)
      (fun adversary n =>
        F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary true n)
      Within (fun n _ => 1 / m n + 4 / 2 ^ n) :=
  fun n _ adversary _ =>
    F.advantage_pedersenHidingGame_le setup adversary n (m n) (hm0 n) (hm n)

/-! ### Sharpness and `1 / m` tightness of fair-coin statistical hiding -/

/-- Uniform zero-key hiding distinguisher: saves the encoded public key word `pkWord`, requests
challenge messages `([] = 0, [true] = 1)`, and outputs `decide (commitment ≠ dropDelimited state)`.
When the key element is `0`, `0` always commits to `encode d 0 = dropDelimited pkWord` while `1`
commits to `encode d (generator d) ≠ encode d 0`. -/
@[expose] def pedersenZeroKeyHidingAdversary : Encryption.WordAdversary where
  choose _ pkWord := pure { msg₀ := [], msg₁ := [true], state := pkWord }
  guess _ state commitment := pure (decide (commitment ≠ dropDelimited state))

/-- `pedersenZeroKeyHidingAdversary` is uniform strict PPT. -/
theorem isPPT_pedersenZeroKeyHidingAdversary : pedersenZeroKeyHidingAdversary.IsPPT := by
  refine ⟨?_, ?_⟩
  · unfold pedersenZeroKeyHidingAdversary
    ppt
  · unfold pedersenZeroKeyHidingAdversary
    dsimp only
    have hdrop : ComputableInPolyTime dropDelimited encBits encBits :=
      ComputableInPolyTime.dropDelimited
    ppt

private theorem typedHidingForKey_zeroKeyAdversary_zero (d : F.Desc) (bit : Bool) (n : ℕ) :
    ProbComp.eval (lrExperiment (fun _ _ _ => true) (F.pedersen d).commitment
      (F.pedersenHidingAdversary pedersenZeroKeyHidingAdversary n d) bit 0) = PMF.pure bit := by
  have hv0 : F.ValidPedersenMessage d [] := ⟨(F.prime_order d).pos, rfl⟩
  have hv1 : F.ValidPedersenMessage d [true] := ⟨(F.prime_order d).one_lt, rfl⟩
  have h0b : ofBits [] = 0 := rfl
  have h1b : ofBits [true] = 1 := rfl
  have hne : F.encode d (F.generator d) ≠ F.encode d 0 :=
    (F.encode_injective d).ne (F.generator_ne_zero d)
  simp only [lrExperiment, pedersenHidingAdversary, pedersenZeroKeyHidingAdversary,
    eval_pedersen_commitment, pedersenCommitLaw, pedersenScheme_encodeKey, encProd_apply,
    encBits_apply, dropDelimited_delimit_append, ite_true, hv0, hv1, and_self, pmf_norm]
  cases bit
  · simp [pedersenCommit, h0b, PMF.bind_const]
  · simp [pedersenCommit, h1b, hne, PMF.bind_const]

/-- **Fixed-key hiding sharpness (`h ≠ 0` is necessary even for fair-coin commitments)**: at the
identity key `h = 0`, `pedersenZeroKeyHidingAdversary` achieves distinguishing advantage `1` in
`F.pedersenScheme.hidingForKey ⟨d, 0⟩` for every group description `d` and parameter `n`. -/
theorem advantage_pedersenHidingForKey_zero_eq_one (d : F.Desc) (n : ℕ) :
    Game.advantage
      (F.pedersenScheme.hidingForKey ⟨d, 0⟩ pedersenZeroKeyHidingAdversary false n)
      (F.pedersenScheme.hidingForKey ⟨d, 0⟩ pedersenZeroKeyHidingAdversary true n) = 1 := by
  have hv0 : F.ValidPedersenMessage d [] := ⟨(F.prime_order d).pos, rfl⟩
  have hv1 : F.ValidPedersenMessage d [true] := ⟨(F.prime_order d).one_lt, rfl⟩
  have hne : F.encode d (F.generator d) ≠ F.encode d 0 :=
    (F.encode_injective d).ne (F.generator_ne_zero d)
  have h0 : (ofBits [] : ZMod (F.order d)) = 0 := by simp [show ofBits [] = 0 from rfl]
  have h1 : (ofBits [true] : ZMod (F.order d)) = 1 := by simp [show ofBits [true] = 1 from rfl]
  have hrun (bit : Bool) :
      F.pedersenScheme.hidingForKey ⟨d, 0⟩ pedersenZeroKeyHidingAdversary bit n = PMF.pure bit := by
    simp only [CommitmentScheme.hidingForKey, pedersenZeroKeyHidingAdversary, pedersenScheme,
      encPedersenKey_apply, encProd_apply, encBits_apply, dropDelimited_delimit_append,
      eval_pedersenCommitProb, hv0, hv1, and_true, pmf_norm]
    cases bit <;>
      simp [pedersenCommit, h0, h1, hne, PMF.bind_const]
  rw [hrun false, hrun true]
  simp [Game.advantage, Game.succProbability]

private theorem advantage_typedHidingGame_zeroKey_ge_inv (setup : ℕ → PMF F.Desc) {n M : ℕ}
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ ≤
      Game.advantage
        (Game.withSetup (setup n) fun d =>
          (F.pedersen d).hidingExperiment
            (F.pedersenHidingAdversary pedersenZeroKeyHidingAdversary n d) false)
        (Game.withSetup (setup n) fun d =>
          (F.pedersen d).hidingExperiment
            (F.pedersenHidingAdversary pedersenZeroKeyHidingAdversary n d) true) := by
  classical
  rcases (setup n).support_nonempty with ⟨d₀, hd₀⟩
  have hM0 : 0 < M := lt_of_lt_of_le (F.prime_order d₀).pos (hM d₀ hd₀)
  let H0 := Game.withSetup (setup n) fun d =>
    (F.pedersen d).hidingExperiment
      (F.pedersenHidingAdversary pedersenZeroKeyHidingAdversary n d) false
  let H1 := Game.withSetup (setup n) fun d =>
    (F.pedersen d).hidingExperiment
      (F.pedersenHidingAdversary pedersenZeroKeyHidingAdversary n d) true
  have hinv : (M : ℝ≥0∞)⁻¹ ≤ ((setup n).bind fun d =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        PMF.pure (decide (α = 0))) true := by
    refine Probability.PMF.le_bind_apply_on_support _ fun d hd => ?_
    rw [Probability.PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, ZMod.card]
    exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hM d hd))
  have hsum :
      ((setup n).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        PMF.pure (decide (α = 0))) true + H0 true =
        H1 true + (setup n).bind (fun _ => PMF.pure false) true := by
    simp only [H0, H1, Game.withSetup, Commitment.Scheme.hidingExperiment, pedersen_keyGen,
      bind_assoc, pure_bind, ProbComp.eval_uniform, pmf_norm]
    refine Probability.PMF.bind_apply_add_eq_on_support fun d _ => ?_
    simpa only [pmf_norm, PMF.bind_const] using
      Probability.PMF.bind_apply_add_eq_on_support (b := true)
        (p := PMF.uniformOfFintype (ZMod (F.order d)))
        (f₁ := fun α => PMF.pure (decide (α = 0)))
        (g₂ := fun α => ProbComp.eval (lrExperiment (fun _ _ _ => true) (F.pedersen d).commitment
          (F.pedersenHidingAdversary pedersenZeroKeyHidingAdversary n d) false
          (α • F.generator d)))
        (f₂ := fun α => ProbComp.eval (lrExperiment (fun _ _ _ => true) (F.pedersen d).commitment
          (F.pedersenHidingAdversary pedersenZeroKeyHidingAdversary n d) true
          (α • F.generator d)))
        (g₁ := fun _ => PMF.pure false)
        fun α _ => by
          by_cases hα : α = 0
          · simp [hα, F.typedHidingForKey_zeroKeyAdversary_zero]
          · have hh : α • F.generator d ≠ 0 := by
              simpa only [zero_smul] using (F.smul_generator_injective d).ne hα
            have heq := Commitment.Scheme.eval_lrExperiment_eq_of_perfectlyHidingAt
              (F.pedersen_perfectlyHidingAt d hh)
              (F.pedersenHidingAdversary pedersenZeroKeyHidingAdversary n d) false true
            simp [hα, heq, add_comm]
  have hdiff : (M : ℝ≥0∞)⁻¹ + H0 true ≤ H1 true := by
    have hz : (setup n).bind (fun _ => PMF.pure false) true = 0 := by simp
    calc (M : ℝ≥0∞)⁻¹ + H0 true
        ≤ ((setup n).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
            PMF.pure (decide (α = 0))) true + H0 true := add_le_add hinv le_rfl
      _ = H1 true := by rw [hsum, hz, add_zero]
  have hcoeff : (M : ℝ≥0)⁻¹ + H0.succProbability ≤ H1.succProbability := by
    ennreal_to_nnreal [Game.succProbability] using hdiff
  have hge : H1.succProbability ≤ Game.advantage H0 H1 + H0.succProbability := by
    game_trans using le_rfl
  exact le_of_add_le_add_right (hcoeff.trans hge)

/-- **`1 / m` hiding tightness**: whenever every group in `(setup n).support` has order at most
`M`, the uniform strict-PPT distinguisher `pedersenZeroKeyHidingAdversary` achieves hiding
advantage at least `(M : ℝ≥0)⁻¹ - 4 / 2 ^ n` in
`F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)`. Combined with
`indistinguishableWithin_pedersenHidingGame`, this proves the `1 / m` term cannot be improved. -/
theorem inv_sub_le_advantage_pedersenHidingGame (setup : ℕ → PMF F.Desc) {n M : ℕ}
    (hM : ∀ d ∈ (setup n).support, F.order d ≤ M) :
    (M : ℝ≥0)⁻¹ - 4 / 2 ^ n ≤
      Game.advantage
        (F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)
          pedersenZeroKeyHidingAdversary false n)
        (F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)
          pedersenZeroKeyHidingAdversary true n) := by
  rw [tsub_le_iff_right]
  refine (F.advantage_typedHidingGame_zeroKey_ge_inv setup hM).trans ?_
  game_trans using
    [F.advantage_pedersenHidingGame_typed_le setup pedersenZeroKeyHidingAdversary false n,
      le_rfl,
      F.advantage_pedersenHidingGame_typed_le setup pedersenZeroKeyHidingAdversary true n]

/-! ### Converse word-level binding reduction from discrete logarithms -/

/-- Turn a word-level discrete-logarithm solver into a Pedersen binding adversary using group
description decoder `decodeDesc`. Given encoded public key word `encodeKey ⟨d, h⟩`, it runs
`αWord ← dlSolver n (decodeDesc (undelimit keyWord), dropDelimited keyWord)` and outputs two
openings of `c = hWord`: `(0, 1)` (`0 • g + 1 • h = h`) and `(ofBits αWord % F.order d, 0)`
(`α • g + 0 • h = h`). Whenever `α ≠ 0` and `dlSolver` recovers `α`, the two openings are a valid
`pedersenScheme` binding collision. -/
@[expose] def pedersenEquivocatorOfDL (decodeDesc : List Bool → F.Desc)
    (dlSolver : ℕ → F.Desc × List Bool → ProbComp (List Bool))
    (n : ℕ) (keyWord : List Bool) :
    ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)) := do
  let d := decodeDesc (undelimit keyWord)
  let hWord := dropDelimited keyWord
  let αWord ← dlSolver n (d, hWord)
  return (hWord, ([], [true]), ((ofBits αWord % F.order d).bits, []))

/-- `pedersenEquivocatorOfDL` preserves uniform strict PPT whenever `decodeDesc` is computable in
polynomial time and `dlSolver` is uniform strict PPT. -/
theorem isPPTOn_pedersenEquivocatorOfDL
    {decodeDesc : List Bool → F.Desc}
    (hdec : ComputableInPolyTime decodeDesc encBits F.encDesc)
    {dlSolver : ℕ → F.Desc × List Bool → ProbComp (List Bool)}
    (hDL : IsPPTOn F.encDiscreteLogInput encBits (fun input => dlSolver input.1 input.2)) :
    IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input => F.pedersenEquivocatorOfDL decodeDesc dlSolver input.1 input.2) := by
  have horder := F.computableInPolyTime_order
  unfold pedersenEquivocatorOfDL
  realize_ppt

private theorem isBindingCollision_pedersenEquivocatorOfDL (d : F.Desc)
    {α : ZMod (F.order d)} (hα : α ≠ 0) {αWord : List Bool}
    (hwin : (ofBits αWord : ZMod (F.order d)) = α) :
    F.pedersenScheme.isBindingCollision ⟨d, α • F.generator d⟩
      (F.encode d (α • F.generator d), ([], [true]),
        ((ofBits αWord % F.order d).bits, [])) = true := by
  have hklt : ofBits αWord % F.order d < F.order d := Nat.mod_lt _ (F.prime_order d).pos
  have hkcast : ((ofBits αWord % F.order d : ℕ) : ZMod (F.order d)) = α := by
    simpa [ZMod.natCast_mod] using hwin
  have hkne : (ofBits αWord % F.order d).bits ≠ [] := by
    intro he
    have h0 : ofBits αWord % F.order d = 0 := by
      rw [← ofBits_bits (ofBits αWord % F.order d), he]
      rfl
    rw [h0, Nat.cast_zero] at hkcast
    exact hα hkcast.symm
  have hv0 : F.pedersenVerify d (α • F.generator d) []
      (F.encode d (α • F.generator d)) [true] = true := by
    simp [pedersenVerify, pedersenCommit, show ofBits [] = 0 from rfl,
      show ofBits [true] = 1 from rfl, (F.prime_order d).pos]
  have hv1 : F.pedersenVerify d (α • F.generator d) (ofBits αWord % F.order d).bits
      (F.encode d (α • F.generator d)) [] = true := by
    simp [pedersenVerify, pedersenCommit, show ofBits [] = 0 from rfl, hklt, ofBits_bits, hkcast]
  simp [CommitmentScheme.isBindingCollision, pedersenScheme, hkne.symm, hv0, hv1]

/-- **Converse word-level binding reduction under `pedersenKeyDistProb`**: whenever every group in
`(setup n).support` has order at least `m > 0` and `decodeDesc` inverts `F.encDesc` on
`(setup n).support`, any discrete-logarithm solver succeeds in `discreteLogGame setup dlSolver n`
with probability at most the binding success probability of
`pedersenEquivocatorOfDL decodeDesc dlSolver` under fair-coin keys `pedersenKeyDistProb setup` plus
`(m : ℝ≥0)⁻¹ + 1 / 2 ^ n`. Paired with
`succProbability_pedersenBindingGame_pedersenKeyDistProb_le`, this characterizes Pedersen binding
under `pedersenKeyDistProb` concretely up to `1 / m + 1 / 2 ^ n`. -/
theorem succProbability_discreteLogGame_le_bindingGame_pedersenKeyDistProb_add
    (decodeDesc : List Bool → F.Desc)
    (setup : ℕ → PMF F.Desc)
    (dlSolver : ℕ → F.Desc × List Bool → ProbComp (List Bool))
    {n m : ℕ} (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d)
    (hdec : ∀ d ∈ (setup n).support, decodeDesc (F.encDesc d) = d) :
    Game.succProbability (F.discreteLogGame setup dlSolver n) ≤
      Game.succProbability
        (F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup)
          (F.pedersenEquivocatorOfDL decodeDesc dlSolver) n) +
        (m : ℝ≥0)⁻¹ + 1 / 2 ^ n := by
  classical
  let Gideal := F.pedersenScheme.bindingGame (F.pedersenKeyDist setup)
    (F.pedersenEquivocatorOfDL decodeDesc dlSolver) n
  let Gprob := F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup)
    (F.pedersenEquivocatorOfDL decodeDesc dlSolver) n
  have hprob : Game.succProbability Gideal ≤ Game.succProbability Gprob + 1 / 2 ^ n := by
    refine Game.succProbability_le_add_of_advantage_le ?_
    rw [Game.advantage_comm]
    exact F.advantage_bind_pedersenKeyDistProb_le setup n _
  have hzero :
      ((setup n).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        PMF.pure (decide (α = 0))) true ≤ (m : ℝ≥0∞)⁻¹ := by
    refine Probability.PMF.bind_apply_le_on_support _ fun d hd => ?_
    rw [Probability.PMF.bind_pure_decide_eq_apply_true', PMF.uniformOfFintype_apply, ZMod.card]
    exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (hm d hd))
  have hdl : (F.discreteLogGame setup dlSolver n) true ≤
      Gideal true + ((setup n).bind fun d => (PMF.uniformOfFintype (ZMod (F.order d))).bind
        fun α => PMF.pure (decide (α = 0))) true := by
    simp only [discreteLogGame, Gideal, CommitmentScheme.bindingGame, pedersenKeyDist,
      pedersenEquivocatorOfDL, pedersenScheme_encodeKey, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, pmf_norm]
    refine Probability.PMF.bind_apply_le_add_on_support (setup n) true fun d hd => ?_
    simp only [hdec d hd]
    refine Probability.PMF.bind_apply_le_add_on_support _ true fun α _ => ?_
    by_cases hα : α = 0
    · simp only [hα, decide_true, PMF.pure_apply, ↓reduceIte]
      exact le_add_of_le_right (PMF.coe_le_one _ _)
    · refine le_add_of_le_left
        (Probability.PMF.bind_apply_mono_on_support _ true fun αWord _ => ?_)
      by_cases hwin : (ofBits αWord : ZMod (F.order d)) = α
      · simp [hwin, F.isBindingCollision_pedersenEquivocatorOfDL d hα hwin]
      · simp [hwin]
  have hideal : Game.succProbability (F.discreteLogGame setup dlSolver n) ≤
      Game.succProbability Gideal + (m : ℝ≥0)⁻¹ := by
    ennreal_to_nnreal [Game.succProbability] using hdl.trans (add_le_add_right hzero _)
  exact (hideal.trans (add_le_add hprob le_rfl)).trans_eq (add_right_comm _ _ _)

end Cslib.Crypto.PrimeOrderGroupFamily
