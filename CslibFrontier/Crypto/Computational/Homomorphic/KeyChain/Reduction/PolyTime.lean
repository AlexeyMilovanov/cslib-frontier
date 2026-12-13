/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Reduction
public import CslibFrontier.Crypto.Computational.Homomorphic.KeyChain.Hybrid.PolyTime
public import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Tactic.RealizePPT

/-!
# Native runtime of the encrypted-link reduction

The actual two-stage reduction is uniform strict PPT. Message selection charges every generated
key and the encoded saved context. Guessing charges total parsing on every saved word, the zero
replacement secret, all simulated encryptions and the complete public artifact passed to its
test. No security, correctness or fixed-width hypothesis is used in these runtime certificates.

## Main results

* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_chooseLinkAt`: sample a complete reduction context.
* `Cslib.Crypto.Homomorphic.Scheme.isPPTOn_guessLink`: run the response on arbitrary saved words.
* `Cslib.Crypto.Homomorphic.Scheme.isPPT_linkAdversaryAt`: admissibility at efficient indices.
* `Cslib.Crypto.Homomorphic.Scheme.isPPT_linkAdversary`: admissibility of uniform dyadic selection.

## References

* [C. Gentry, *Fully homomorphic encryption using ideal lattices*, Section 2][Gentry2009]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Section 11.2][BonehShoup2023]
-/

public section

namespace Cslib.Crypto.Homomorphic.Scheme

open Probability Turing.MultiTapeTM
open scoped Encryption

variable {E : Scheme}
  (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) E.keyGen)
  (hencrypt : IsPPTOn (encProd encUnary (encProd encBits encBool)) encBits
    (fun p => E.encrypt p.1 p.2.1 p.2.2))
  {test : ℕ → (List (List Bool) × List (List (List Bool))) → ProbComp Bool}
  (htest : IsPPTOn
    (encProd encUnary (encProd (encList encBits) (encList (encList encBits)))) encBool
    (fun p => test p.1 p.2))
  {α : Type} {input : α ↪ List Bool}

include hkeyGen in
/-- Sample all known keys and encode the actual context, charging every saved secret bit. -/
@[fun_prop]
theorem isPPTOn_chooseLinkAt {n beforeCount afterCount bitIndex : α → ℕ}
    {challengePk : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbefore : ComputableInPolyTime beforeCount input encUnary)
    (hafter : ComputableInPolyTime afterCount input encUnary)
    (hindex : ComputableInPolyTime bitIndex input encUnary)
    (hpk : ComputableInPolyTime challengePk input encBits) :
    IsPPTOn input (Encryption.encChoiceOut encBool)
      (fun a => E.chooseLinkAt (n a) (beforeCount a) (afterCount a) (bitIndex a)
        (challengePk a)) := by
  realize_ppt [chooseLinkAt, activeLinkState, rejectLinkChoice]

include hencrypt htest in
/-- The guessing stage is native strict PPT on every saved string, including malformed ones. -/
@[fun_prop]
theorem isPPTOn_guessLink {n : α → ℕ} {state challengeCiphertext : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hstate : ComputableInPolyTime state input encBits)
    (hchallenge : ComputableInPolyTime challengeCiphertext input encBits) :
    IsPPTOn input encBool
      (fun a => E.guessLink test (n a) (state a) (challengeCiphertext a)) := by
  realize_ppt [guessLink]

include hkeyGen hencrypt htest

/-- Efficient unary index families give one admissible chosen-message adversary. -/
theorem isPPT_linkAdversaryAt {beforeCount afterCount bitIndex : ℕ → ℕ}
    (hbefore : ComputableInPolyTime beforeCount encUnary encUnary)
    (hafter : ComputableInPolyTime afterCount encUnary encUnary)
    (hindex : ComputableInPolyTime bitIndex encUnary encUnary) :
    (E.linkAdversaryAt beforeCount afterCount bitIndex test).IsPPT := by
  constructor <;> realize_ppt [linkAdversaryAt]

/-- Uniform dyadic link and bit selection remains strict PPT, including rejected padding. -/
theorem isPPT_linkAdversary {depth capacity : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hcapacity : ComputableInPolyTime capacity encUnary encUnary) :
    (E.linkAdversary depth capacity test).IsPPT := by
  constructor <;> realize_ppt [linkAdversary]

end Cslib.Crypto.Homomorphic.Scheme
