/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PedersenCommitment.PublicOperations
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Fair-coin key generation, hiding, and binding for Pedersen commitments

`PrimeOrderGroupFamily.pedersenKeyGenProb` and `PrimeOrderGroupFamily.pedersenKeyDistProb` sample
Pedersen's key exponent using the bounded `sampleExp` program (`ProbComp.sampleModNat`), paired
with `pedersenCommitProb` (used directly by `pedersenScheme.commitDist`) to give native fair-coin
hiding and binding theorems for `F.pedersenScheme` under `F.pedersenKeyDistProb setup`:

* `F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)` and its executable `ProbComp Bool`
  realization `pedersenHidingProbExperiment` (where both key generation and challenge commitment
  sampling use `sampleExp`, with advantage at most `1 / m + 4 / 2 ^ n`, native
  `CommitmentScheme.StatisticalHiding` via `pedersenScheme_statisticalHiding`, and uniform
  strict-PPT certificate `isPPTOn_pedersenHidingProbExperiment`);
* `F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup)` (`CommitmentScheme.Binding` under
  `F.DiscreteLog setup`, `DiscreteLog.pedersenScheme_binding_pedersenKeyDistProb`).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pedersenKeyDistProb`: bounded fair-coin Pedersen key
  generation and setup distribution.
* `Cslib.Crypto.PrimeOrderGroupFamily.pedersenHidingProbExperiment`: executable `ProbComp Bool`
  realization of `pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)`.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.length_opening_pedersenCommitProb_le`: opening-length bound
  for `pedersenCommitProb`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_pedersenKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_pedersenHidingProbExperiment`: uniform strict-PPT
  certificates for key generation and the native hiding experiment.
* `Cslib.Crypto.PrimeOrderGroupFamily.eval_pedersenKeyGenProb`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_pedersenKeyGenProb_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_pedersenKeyDistProb_le`: exact output law and
  `1 / 2 ^ n` continuation error against ideal key generation.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_pedersenHidingGame_typed_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.advantage_pedersenHidingGame_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.pedersenScheme_statisticalHiding`: concrete and asymptotic
  unconditional `CommitmentScheme.StatisticalHiding` of `pedersenScheme` under
  `pedersenKeyDistProb`.
* `Cslib.Crypto.PrimeOrderGroupFamily.eval_pedersenHidingProbExperiment`,
  `Cslib.Crypto.PrimeOrderGroupFamily.bind_eval_pedersenHidingProbExperiment`: exact equivalence
  between `pedersenHidingProbExperiment` and `pedersenScheme.hidingGame (F.pedersenKeyDistProb
  setup)`.
* `Cslib.Crypto.PrimeOrderGroupFamily.succProbability_pedersenBindingGame_pedersenKeyDistProb_le`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog.pedersenScheme_binding_pedersenKeyDistProb`:
  concrete and asymptotic computational `CommitmentScheme.Binding` of `pedersenScheme` under
  `pedersenKeyDistProb`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped NNReal Encryption

variable (F : PrimeOrderGroupFamily)

/-- Every supported opening of `pedersenCommitProb` has at most the bit length of the public group
order. -/
theorem length_opening_pedersenCommitProb_le (n : ℕ) (key : F.PedersenKey)
    {message : List Bool} {co : List Bool × List Bool}
    (hco : co ∈ (ProbComp.eval (F.pedersenCommitProb n key message)).support) :
    co.2.length ≤ (encNat (F.order key.desc)).length := by
  rw [F.eval_pedersenCommitProb, PMF.support_map] at hco
  obtain ⟨r, _, rfl⟩ := hco
  simpa only [encNat_apply, ← Nat.size_eq_bits_len] using
    Nat.size_le_size (ZMod.val_lt r).le

/-! ### Bounded fair-coin Pedersen key generation -/

/-- Sample a bounded approximately uniform key exponent `α ← F.sampleExp n d` and return the
Pedersen commitment key `⟨d, (α : ZMod (F.order d)) • F.generator d⟩`. -/
@[expose] noncomputable def pedersenKeyGenProb (n : ℕ) (d : F.Desc) : ProbComp F.PedersenKey := do
  let α ← F.sampleExp n d
  return ⟨d, (α : ZMod (F.order d)) • F.generator d⟩

/-- `pedersenKeyGenProb` is uniformly strict PPT in `(n, d)` with output encoding
`F.pedersenScheme.encodeKey`. -/
theorem isPPTOn_pedersenKeyGenProb :
    IsPPTOn (encProd encUnary F.encDesc) F.pedersenScheme.encodeKey
      (fun p : ℕ × F.Desc => F.pedersenKeyGenProb p.1 p.2) := by
  realize_ppt [pedersenKeyGenProb, pedersenScheme]

/-- The output law of `pedersenKeyGenProb n d` is the key map `α ↦ ⟨d, α • g⟩` applied to the
approximately uniform residue law `(ProbComp.eval (F.sampleExp n d)).map Nat.cast`. -/
theorem eval_pedersenKeyGenProb (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.pedersenKeyGenProb n d) =
      ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).map
        (fun α => (⟨d, α • F.generator d⟩ : F.PedersenKey)) := by
  simp only [pedersenKeyGenProb, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_comp]
  rfl

/-- Every randomized Boolean continuation changes by at most `1 / 2 ^ n` when `pedersenKeyGenProb`
is replaced by an exact uniform exponent `α ← PMF.uniformOfFintype (ZMod (F.order d))`. -/
theorem advantage_bind_pedersenKeyGenProb_le (n : ℕ) (d : F.Desc)
    (continuation : F.PedersenKey → Game) :
    Game.advantage ((ProbComp.eval (F.pedersenKeyGenProb n d)).bind continuation)
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        continuation ⟨d, α • F.generator d⟩) ≤ 1 / 2 ^ n := by
  rw [F.eval_pedersenKeyGenProb]
  simpa only [PMF.bind_map, Function.comp_def] using
    F.advantage_bind_sampleExp_le n d (fun α => continuation ⟨d, α • F.generator d⟩)

/-- Draw `d ← setup n` and run `F.pedersenKeyGenProb n d` to sample a Pedersen key using
bounded fair-coin exponent sampling. -/
@[expose] noncomputable def pedersenKeyDistProb (setup : ℕ → PMF F.Desc) (n : ℕ) :
    PMF F.PedersenKey := do
  let d ← setup n
  ProbComp.eval (F.pedersenKeyGenProb n d)

/-- Replacing `pedersenKeyDistProb setup n` with the ideal key distribution
`pedersenKeyDist setup n` changes any Boolean game continuation by at most `1 / 2 ^ n`. -/
theorem advantage_bind_pedersenKeyDistProb_le (setup : ℕ → PMF F.Desc) (n : ℕ)
    (continuation : F.PedersenKey → Game) :
    Game.advantage ((F.pedersenKeyDistProb setup n).bind continuation)
      ((F.pedersenKeyDist setup n).bind continuation) ≤ 1 / 2 ^ n := by
  simp only [pedersenKeyDistProb, pedersenKeyDist, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  peel_binds d
  exact F.advantage_bind_pedersenKeyGenProb_le n d continuation

/-! ### Native chosen-message hiding and binding under `pedersenKeyDistProb` -/

/-- Bounded fair-coin key and commitment sampling places
`F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)` within `2 / 2 ^ n` of the typed ideal
hiding experiment of `F.pedersen d` averaged over `setup n`. -/
theorem advantage_pedersenHidingGame_typed_le (setup : ℕ → PMF F.Desc)
    (adversary : Encryption.WordAdversary) (bit : Bool) (n : ℕ) :
    Game.advantage
      (F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary bit n)
      (Game.withSetup (setup n) fun d =>
        (F.pedersen d).hidingExperiment (F.pedersenHidingAdversary adversary n d) bit) ≤
      2 / 2 ^ n := by
  have hmid :
      Game.advantage
        (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup) adversary bit n)
        (Game.withSetup (setup n) fun d =>
          (F.pedersen d).hidingExperiment (F.pedersenHidingAdversary adversary n d) bit) ≤
        1 / 2 ^ n := by
    simp only [CommitmentScheme.hidingGame, pedersenKeyDist, Game.withSetup,
      Commitment.Scheme.hidingExperiment, pedersen_keyGen, bind_assoc, pure_bind,
      ProbComp.eval_bind, ProbComp.eval_uniform, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind]
    peel_binds d
    peel_binds α
    exact F.advantage_pedersenHidingForKey_typed_le adversary bit n d (α • F.generator d)
  have hkey :
      Game.advantage
        (F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary bit n)
        (F.pedersenScheme.hidingGame (F.pedersenKeyDist setup) adversary bit n) ≤ 1 / 2 ^ n :=
    F.advantage_bind_pedersenKeyDistProb_le setup n
      (fun key => F.pedersenScheme.hidingForKey key adversary bit n)
  game_trans using [hkey, hmid]

/-- **Unconditional hiding bound for `pedersenScheme` under `pedersenKeyDistProb`**: when every
supported group at parameter `n` has order at least `m > 0`, any (even computationally unbounded)
`Encryption.WordAdversary` has distinguishing advantage at most `1 / m + 4 / 2 ^ n` in
`F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)`. -/
theorem advantage_pedersenHidingGame_le (setup : ℕ → PMF F.Desc)
    (adversary : Encryption.WordAdversary) (n m : ℕ)
    (hm0 : 0 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    Game.advantage
      (F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary false n)
      (F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary true n) ≤
      1 / m + 4 / 2 ^ n := by
  have htyped :
      Game.advantage
        (Game.withSetup (setup n) fun d =>
          (F.pedersen d).hidingExperiment (F.pedersenHidingAdversary adversary n d) false)
        (Game.withSetup (setup n) fun d =>
          (F.pedersen d).hidingExperiment (F.pedersenHidingAdversary adversary n d) true) ≤
        1 / m := by
    rw [one_div]
    exact Game.advantage_withSetup_le _ _ _ fun d hd =>
      (F.advantage_pedersen_hidingExperiment_le d _).trans
        (inv_anti₀ (Nat.cast_pos.mpr hm0) (Nat.cast_le.mpr (hm d hd)))
  game_trans using [
    F.advantage_pedersenHidingGame_typed_le setup adversary false n,
    htyped,
    F.advantage_pedersenHidingGame_typed_le setup adversary true n]

/-- **Native statistical hiding (`CommitmentScheme.StatisticalHiding`) of `pedersenScheme` under
`pedersenKeyDistProb`** ([Pedersen1991], Section 3, Theorem 3.1, statistical variant;
[BonehShoup2023], Section 8.12, pp. 344 and 346, and Exercise 20.5): when every supported group at
parameter `n` has order at least `m n > 0` and `1 / m n` is negligible, every (even computationally
unbounded) `Encryption.WordAdversary` has negligible advantage in
`F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)`, where both key generation
(`pedersenKeyGenProb`) and commitment randomness (`pedersenCommitProb`) use bounded fair-coin
sampling. -/
theorem pedersenScheme_statisticalHiding (setup : ℕ → PMF F.Desc)
    {m : ℕ → ℕ} (hm0 : ∀ n, 0 < m n) (hm : ∀ n, ∀ d ∈ (setup n).support, m n ≤ F.order d)
    (hinv : Negligible fun n => (1 / m n : ℝ≥0)) :
    F.pedersenScheme.StatisticalHiding (F.pedersenKeyDistProb setup) := by
  intro adversary _
  negligible using fun n =>
    F.advantage_pedersenHidingGame_le setup adversary n (m n) (hm0 n) (hm n)

/-- Executable `ProbComp Bool` hiding experiment at group description `d`: sample a key with
`pedersenKeyGenProb n d`, run `adversary.choose` on the encoded key, check message validity with
`validPedersenMessageBool`, sample the challenge commitment with `pedersenCommitProb`, and run
`adversary.guess`. -/
noncomputable def pedersenHidingProbExperiment (adversary : Encryption.WordAdversary)
    (bit : Bool) (n : ℕ) (d : F.Desc) : ProbComp Bool := do
  let key ← F.pedersenKeyGenProb n d
  let choice ← adversary.choose n (F.pedersenScheme.encodeKey key)
  let msg :=
    if bit && F.validPedersenMessageBool key.desc choice.msg₀ &&
        F.validPedersenMessageBool key.desc choice.msg₁ then choice.msg₁
    else choice.msg₀
  let ⟨commitment, _⟩ ← F.pedersenCommitProb n key msg
  adversary.guess n choice.state commitment

/-- Evaluating `pedersenHidingProbExperiment` at a fixed group description `d` runs
`pedersenKeyGenProb n d` followed by `F.pedersenScheme.hidingForKey`. -/
theorem eval_pedersenHidingProbExperiment (adversary : Encryption.WordAdversary)
    (bit : Bool) (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.pedersenHidingProbExperiment adversary bit n d) =
      (ProbComp.eval (F.pedersenKeyGenProb n d)).bind fun key =>
        F.pedersenScheme.hidingForKey key adversary bit n := by
  classical
  simp only [pedersenHidingProbExperiment, CommitmentScheme.hidingForKey, pedersenScheme,
    ProbComp.eval_bind, PMF.monad_bind_eq_bind]
  congr 1 with key : 1
  congr 1 with choice : 1
  by_cases hv0 : F.ValidPedersenMessage key.desc choice.msg₀ <;>
    by_cases hv1 : F.ValidPedersenMessage key.desc choice.msg₁ <;> cases bit <;>
    simp [hv0, hv1]

/-- Averaging `pedersenHidingProbExperiment` over `d ← setup n` yields
`F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup)`. -/
theorem bind_eval_pedersenHidingProbExperiment (setup : ℕ → PMF F.Desc)
    (adversary : Encryption.WordAdversary) (bit : Bool) (n : ℕ) :
    ((setup n).bind fun d => ProbComp.eval (F.pedersenHidingProbExperiment adversary bit n d)) =
      F.pedersenScheme.hidingGame (F.pedersenKeyDistProb setup) adversary bit n := by
  simp only [eval_pedersenHidingProbExperiment, CommitmentScheme.hidingGame, pedersenKeyDistProb,
    PMF.monad_bind_eq_bind, PMF.bind_bind]

/-- `pedersenHidingProbExperiment` is uniformly strict PPT in `(n, d)` whenever `adversary` is a
uniform strict PPT `Encryption.WordAdversary`. -/
theorem isPPTOn_pedersenHidingProbExperiment {adversary : Encryption.WordAdversary}
    (hA : adversary.IsPPT) (bit : Bool) :
    IsPPTOn (encProd encUnary F.encDesc) encBool
      (fun p : ℕ × F.Desc => F.pedersenHidingProbExperiment adversary bit p.1 p.2) := by
  have hkg := F.isPPTOn_pedersenKeyGenProb
  have hcm := F.isPPTOn_pedersenCommitProb
  realize_ppt [pedersenHidingProbExperiment, pedersenScheme]

private theorem advantage_pedersenBindingGame_pedersenKeyDistProb_bindingGame_le
    (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool →
      ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)))
    (n : ℕ) :
    Game.advantage (F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup) adversary n)
      (F.pedersenScheme.bindingGame (F.pedersenKeyDist setup) adversary n) ≤ 1 / 2 ^ n :=
  F.advantage_bind_pedersenKeyDistProb_le setup n fun key =>
    (ProbComp.eval (adversary n (F.pedersenScheme.encodeKey key))).bind fun out =>
      pure (F.pedersenScheme.isBindingCollision key out)

/-- **Binding-to-discrete-logarithm bound under `pedersenKeyDistProb`**: at parameter `n`, the
binding success probability under `pedersenKeyDistProb setup` is at most the discrete-logarithm
success probability of `pedersenToDLAdversary adversary` plus `1 / 2 ^ n`. -/
theorem succProbability_pedersenBindingGame_pedersenKeyDistProb_le (setup : ℕ → PMF F.Desc)
    (adversary : ℕ → List Bool →
      ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)))
    (n : ℕ) :
    Game.succProbability
      (F.pedersenScheme.bindingGame (F.pedersenKeyDistProb setup) adversary n) ≤
      Game.succProbability (F.discreteLogGame setup (F.pedersenToDLAdversary adversary) n) +
        1 / 2 ^ n :=
  (Game.succProbability_le_add_of_advantage_le
    (F.advantage_pedersenBindingGame_pedersenKeyDistProb_bindingGame_le setup adversary n)).trans
    (add_le_add (F.succProbability_pedersenBindingGame_le_discreteLogGame setup adversary n) le_rfl)

/-- **Computational binding (`CommitmentScheme.Binding`) of `pedersenScheme` under
`pedersenKeyDistProb` and the discrete-logarithm assumption**. -/
theorem DiscreteLog.pedersenScheme_binding_pedersenKeyDistProb {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup) :
    F.pedersenScheme.Binding (F.pedersenKeyDistProb setup) := by
  intro adversary hA
  have hdl := hDL (F.pedersenToDLAdversary adversary) (F.isPPTOn_pedersenToDLAdversary hA)
  negligible using fun n =>
    F.succProbability_pedersenBindingGame_pedersenKeyDistProb_le setup adversary n

end Cslib.Crypto.PrimeOrderGroupFamily
