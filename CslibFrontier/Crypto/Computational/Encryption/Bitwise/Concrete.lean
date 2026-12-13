/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Converse reduction for bitwise public-key encryption

Zero-loss single-bit converse reduction for `Cslib.Crypto.Encryption.bitwiseEncrypt` from
`CslibFrontier/Crypto/Computational/Encryption/Bitwise.lean`.

## Main definitions

* `Cslib.Crypto.Encryption.singleToWordAdversary`: lifts any single-bit `Adversary` to a `1`-bit
  `WordAdversary`.

## Main results

* `Cslib.Crypto.Encryption.isPPT_singleToWordAdversary`,
  `Cslib.Crypto.Encryption.eval_gameOn_singleToWordAdversary`: uniform strict-PPT certificate and
  exact experiment-distribution preservation for `singleToWordAdversary` whenever `valid` admits
  all `1`-bit pairs.
* `Cslib.Crypto.Encryption.indcpa_of_indcpaOn_bitwiseEncrypt`: asymptotic converse showing that
  `INDCPAOn valid encBits keyGen (bitwiseEncrypt encrypt)` (in particular `WordINDCPA`) implies
  single-bit `INDCPA keyGen encrypt` whenever `valid` admits all `1`-bit pairs.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.2 (Attack Game 11.1, p. 436).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 12.2.2 (Claim 12.7 is the forward coordinate-hybrid construction complementary to this
  single-bit converse).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Zero-loss converse via single-bit challenge embedding -/

/-- Embed any single-bit adversary `D : Adversary` into `WordAdversary` by lifting its bit pair
`(b₀, b₁)` to `([b₀], [b₁])` and extracting the first framed ciphertext in `guess`. -/
def singleToWordAdversary (D : Adversary) : WordAdversary where
  choose n pk := do
    let choice ← D.choose n pk
    return { msg₀ := [choice.msg₀], msg₁ := [choice.msg₁], state := choice.state }
  guess n st ct :=
    D.guess n st ((frames ct).headD [])

/-- `singleToWordAdversary D` is uniform strict PPT whenever `D` is. -/
theorem isPPT_singleToWordAdversary {D : Adversary} (hD : D.IsPPT) :
    (singleToWordAdversary D).IsPPT where
  choose := by
    have _ := hD.choose.on
    realize_ppt [singleToWordAdversary]
  guess := by
    have _ := computableInPolyTime_frames
    have _ := hD.guess
    realize_ppt [singleToWordAdversary, encGuessInput]

/-- On any scheme where `valid` accepts every `1`-bit pair `([b₀], [b₁])` on `(keyGen n).support`,
playing `gameOn valid keyGen (bitwiseEncrypt encrypt)` with `singleToWordAdversary D` has the exact
same distribution as playing single-bit `game keyGen encrypt` with `D`. -/
theorem eval_gameOn_singleToWordAdversary
    (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (D : Adversary) (bit : Bool) (n : ℕ)
    (h1 : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ b₀ b₁ : Bool,
      valid n keys.1 [b₀] [b₁] = true) :
    ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) (singleToWordAdversary D) bit n) =
      ProbComp.eval (game keyGen encrypt D bit n) := by
  simp only [gameOn, game, singleToWordAdversary, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  refine congrArg (PMF.bind _) (funext fun ⟨⟨b₀, b₁⟩, st⟩ => ?_)
  simp only [h1 keys hkeys, ↓reduceIte]
  have hbit :
      (if bit then ([b₁] : List Bool) else [b₀]) = [if bit then b₁ else b₀] := by
    cases bit <;> rfl
  rw [hbit]
  simp only [bitwiseEncrypt, List.mapM_cons, List.mapM_nil, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind,
    PMF.pure_map, frames_encList]
  rfl

/-- Asymptotic single-bit converse for `bitwiseEncrypt`: whenever `valid` admits all `1`-bit pairs
`([b₀], [b₁])` on supported keys (in particular for `WordINDCPA`), `INDCPAOn` security of
`bitwiseEncrypt encrypt` implies single-bit `INDCPA keyGen encrypt`. -/
theorem indcpa_of_indcpaOn_bitwiseEncrypt
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (h1 : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ b₀ b₁ : Bool,
      valid n keys.1 [b₀] [b₁] = true)
    (h : INDCPAOn valid encBits keyGen (bitwiseEncrypt encrypt)) :
    INDCPA keyGen encrypt := by
  intro D hD
  simpa only [eval_gameOn_singleToWordAdversary valid keyGen encrypt D false _ (h1 _),
    eval_gameOn_singleToWordAdversary valid keyGen encrypt D true _ (h1 _)] using
    h (singleToWordAdversary D) (isPPT_singleToWordAdversary hD)

end Cslib.Crypto.Encryption
