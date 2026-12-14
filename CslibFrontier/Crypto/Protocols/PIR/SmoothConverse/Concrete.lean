/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.PIR.Concrete
public import CslibFrontier.Crypto.Protocols.PIR.SmoothConverse

/-!
# Concrete Smooth-Code Converse Bounds and Threshold Attacks for PIR

This module lifts the PIR-to-smooth-code converse and single-server alphabet threshold in
`CslibFrontier.Crypto.Protocols.PIR.SmoothConverse` to the shared concrete `serverPrivacyGame`
interface in `CslibFrontier.Crypto.Protocols.PIR.Concrete`:

* `isSmoothDecoder_of_indistinguishableWithin` turns `Game.IndistinguishableWithin` against a fixed
  reference index `i₀` (with bound `δ n r`) and `P.Recovers ε` into a smooth decoder for
  `smoothCode P i₀` via `isStatPrivateAt_of_indistinguishableWithin`, whenever all deterministic
  Boolean query predicates `queryPredicateDistinguisher p` are admitted at `(n, r)`.
* `not_serverPrivacyGame_indistinguishableWithin_of_card_lt` combines the library's single-server
  specialization of GKST Lemma 7.1 with its separate single-query code lower bound
  (`OneQuery.lean`), refuting pairwise `Game.IndistinguishableWithin` on `serverPrivacyGame` at
  error `δ n r` whenever `|A| - 1 < |ι| * (ε - (δ n r : ℝ) / 2)^2`, `(δ n r : ℝ) / 2 ≤ ε`,
  `P.Recovers ε`, and all deterministic Boolean query predicates are admitted at `(n, r)`.

## Main results

* `Cslib.Crypto.Protocols.PIR.isSmoothDecoder_of_indistinguishableWithin`: concrete
  `serverPrivacyGame` indistinguishability against reference index `i₀` yields a smooth decoder
  for `smoothCode P i₀`.
* `Cslib.Crypto.Protocols.PIR.not_serverPrivacyGame_indistinguishableWithin_of_card_lt`:
  single-server alphabet threshold below which `P` refutes pairwise `Game.IndistinguishableWithin`
  on `serverPrivacyGame`.

## References

* [O. Goldreich, H. Karloff, L. J. Schulman, L. Trevisan, *Lower bounds for linear locally
  decodable codes and private information retrieval*][GoldreichKarloffSchulmanTrevisan2006],
  Section 7.1 (Lemma 7.1); combined here with `OneQuery.lean` for the single-server
  answer-alphabet bound.
-/

public section

namespace Cslib.Crypto.Protocols.PIR

open Cslib.Crypto Cslib.Code
open scoped NNReal

/-! ### 1. Concrete smooth-decoder converse from reference-index privacy -/

section ConcreteBounds

variable {ι S R Q A : Type}

/-- Concrete `Game.IndistinguishableWithin` against reference index `i₀` at `(n, r)` (admitting
all deterministic Boolean query predicates `queryPredicateDistinguisher p`) and `P.Recovers ε`
make `smoothDecoder P i₀` a smooth decoder for `smoothCode P i₀` with parameters
`(|S|, |S| + 1, ε - |S| * (δ n r : ℝ) / 2)`. -/
theorem isSmoothDecoder_of_indistinguishableWithin [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    (P : Scheme ι S R Q A) (i₀ : ι) {δ : ℕ → Resource → ℝ≥0} {ε : ℝ}
    {n : ℕ} {r : Resource}
    (hadm : ∀ p : Q → Bool, Within n r (queryPredicateDistinguisher p))
    (hsec : ∀ s i, Game.IndistinguishableWithin (serverPrivacyGame P s i)
      (serverPrivacyGame P s i₀) Within δ)
    (hrec : P.Recovers ε) :
    IsSmoothDecoder (smoothCode P i₀) (Fintype.card S) (Fintype.card S + 1)
      (ε - Fintype.card S * (δ n r : ℝ) / 2) (smoothDecoder P i₀) :=
  isSmoothDecoder_smoothDecoder P i₀
    (isStatPrivateAt_of_indistinguishableWithin hadm hsec) hrec

end ConcreteBounds

/-! ### 2. Single-server converse threshold refutation -/

section ThresholdAttacks

/-- **Converse threshold impossibility for concrete single-server PIR**: combining the library's
single-server specialization of GKST Lemma 7.1 (which itself treats two-server PIR and smooth-code
conversion) with its separate single-query lower bound (`OneQuery.lean`) gives the threshold
`|A| - 1 < |ι| * (ε - (δ n r : ℝ) / 2)^2` (with `(δ n r : ℝ) / 2 ≤ ε`), below which any
single-server PIR scheme satisfying `P.Recovers ε` refutes pairwise
`Game.IndistinguishableWithin` on `serverPrivacyGame` at concrete error surface `δ` over any
`{Within}` admitting deterministic Boolean query predicates at `(n, r)`. -/
theorem not_serverPrivacyGame_indistinguishableWithin_of_card_lt {ι S R Q A : Type}
    [Fintype ι] [Unique S] [Finite Q] [Fintype A] [Nonempty A] {Resource : Type*}
    {Within : ℕ → Resource → (ℕ → Q → ProbComp Bool) → Prop}
    (P : Scheme ι S R Q A) {δ : ℕ → Resource → ℝ≥0} {ε : ℝ} {n : ℕ} {r : Resource}
    (hε : (δ n r : ℝ) / 2 ≤ ε) (hrec : P.Recovers ε)
    (hbelow : (Fintype.card A : ℝ) - 1 < (Fintype.card ι : ℝ) * (ε - (δ n r : ℝ) / 2) ^ 2)
    (hadm : ∀ p : Q → Bool, Within n r (queryPredicateDistinguisher p)) :
    ¬ ∀ s i₀ i₁, Game.IndistinguishableWithin (serverPrivacyGame P s i₀)
        (serverPrivacyGame P s i₁) Within δ :=
  fun hsec => not_le_of_gt hbelow
    (card_mul_sq_le_card_answer_sub_one_of_statPrivate P hε
      (isStatPrivate_of_indistinguishableWithin hadm hsec) hrec)

end ThresholdAttacks

end Cslib.Crypto.Protocols.PIR
