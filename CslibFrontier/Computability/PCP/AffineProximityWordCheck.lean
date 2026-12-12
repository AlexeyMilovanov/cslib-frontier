/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.AffineProximityCheck
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
import CslibFrontier.Foundations.FieldTheory.Finite.Coordinates

/-!
# Word requests for the affine proximity verifier

The labeling, comparison and quotient words use distinct channels with fixed-width field
addresses and replies. The two supplied proof codecs carry the auxiliary proof requests.
The word verifier uses only the prescribed prefix of each reply. Against oracles provided by
the codec, the typed and word programs have the same law. The word program preserves the
typed fair-bit and external-call bounds. Running-time certification is tracked in #8457.

## Main results

* `Cslib.PCP.eval_run_affineProximityWordCheck`: agreement with the typed verifier.
* `Cslib.PCP.isCostBounded_affineProximityWordCheck`: the fair-bit and word-query budget.
-/

public section

namespace Cslib.PCP

open OracleComp Module Probability

/-- Word-operation tags for the labeling word, labeling proof, comparison word, quotient
word and quotient proof, in that order. The tags of each proof codec are kept within
its own channel. -/
abbrev AffineProximityWordOp (OpLabel OpQuotient : Type) : Type :=
  (Unit ⊕ OpLabel) ⊕ Unit ⊕ Unit ⊕ OpQuotient

variable {F OpLabel OpQuotient κLabel κQuotient : Type}
  [Field F] [Algebra (ZMod 2) F] {n : ℕ}
  {labelSpec : OracleSpec κLabel} {quotientSpec : OracleSpec κQuotient}

/-- Field addresses and replies are the `n` coordinate bits in the order of the basis.
The two proof codecs keep their own request payloads and reply encodings. -/
noncomputable def affineProximityOracleCodec (B : Basis (Fin n) (ZMod 2) F)
    (labelCodec : OracleCodec OpLabel κLabel labelSpec)
    (quotientCodec : OracleCodec OpQuotient κQuotient quotientSpec) :
    OracleCodec (AffineProximityWordOp OpLabel OpQuotient) _
      (AffineProximityOracleSpec F labelSpec quotientSpec) :=
  let bits := (BinaryField.basisEquivBits B).toEquiv
  let field : OracleCodec Unit F (fun _ => F) :=
    { (OracleCodec.bitString n).comap bits (fun _ => bits.toEmbedding) with
      encodeQuery := fun x => ((), BinaryField.fieldBits B x)
      encodeReply := fun _ => BinaryField.fieldBits B }
  (field.sum labelCodec).sum (field.sum (field.sum quotientCodec))

private def replyCap (n : ℕ) (labelCap : κLabel → ℕ) (quotientCap : κQuotient → ℕ) :
    ((F ⊕ κLabel) ⊕ F ⊕ F ⊕ κQuotient) → ℕ
  | .inl (.inl _) | .inr (.inl _) | .inr (.inr (.inl _)) => n
  | .inl (.inr q) => labelCap q
  | .inr (.inr (.inr q)) => quotientCap q

private noncomputable def decodeReply (B : Basis (Fin n) (ZMod 2) F)
    (decodeLabel : (q : κLabel) → List Bool → labelSpec q)
    (decodeQuotient : (q : κQuotient) → List Bool → quotientSpec q) :
    (q : (F ⊕ κLabel) ⊕ F ⊕ F ⊕ κQuotient) → List Bool →
      AffineProximityOracleSpec F labelSpec quotientSpec q
  | .inl (.inl _) | .inr (.inl _) | .inr (.inr (.inl _)) => BinaryField.fieldOfBits B
  | .inl (.inr q) => decodeLabel q
  | .inr (.inr (.inr q)) => decodeQuotient q

variable (B : Basis (Fin n) (ZMod 2) F)
  (labelCodec : OracleCodec OpLabel κLabel labelSpec)
  (quotientCodec : OracleCodec OpQuotient κQuotient quotientSpec)
  (labelCap : κLabel → ℕ) (quotientCap : κQuotient → ℕ)
  (decodeLabel : (q : κLabel) → List Bool → labelSpec q)
  (decodeQuotient : (q : κQuotient) → List Bool → quotientSpec q)
  [DecidableEq F] {k : ℕ}
  (constraint : MvPolynomial (Fin (k + 1)) F) (scale offset : Fin k → F)
  (H : Finset F) (rLabel rQuotient l : ℕ) (point : List Bool → F)
  (checkLabeling : List Bool → OracleComp ((fun _ : F => F) ⊕ₒ labelSpec) Bool)
  (checkQuotient : List Bool → OracleComp ((fun _ : F => F) ⊕ₒ quotientSpec) Bool)

/-- Run the shared-tape verifier on word channels. For a field reply, consume at most `n`
bits and interpret missing coordinates as zero. Each proof reply is truncated to its
supplied cap before decoding. -/
noncomputable def affineProximityWordCheck : FunctionOracleComp
    (AffineProximityWordOp OpLabel OpQuotient) Bool :=
  (affineProximityOracleCodec B labelCodec quotientCodec).toWord
    (replyCap n labelCap quotientCap) (decodeReply B decodeLabel decodeQuotient)
    (affineProximityRandomCheck constraint scale offset H rLabel rQuotient l point
      checkLabeling checkQuotient)

/-- Replacing typed calls with word requests preserves the fair-bit and external-query
budget of the shared-tape program on every reply path. -/
theorem isCostBounded_affineProximityWordCheck {qLabel qQuotient : ℕ}
    (hlabel : ∀ seed, seed.length = rLabel → (checkLabeling seed).IsQueryBounded qLabel)
    (hquotient : ∀ seed, seed.length = rQuotient → (checkQuotient seed).IsQueryBounded qQuotient)
    (coinPrice : ℕ → ℕ) (queryPrice : ℕ) :
    IsCostBounded (Sum.elim coinPrice (fun _ => queryPrice))
      (affineProximityWordCheck B labelCodec quotientCodec labelCap quotientCap
        decodeLabel decodeQuotient constraint scale offset H rLabel rQuotient l point
        checkLabeling checkQuotient)
      (max rLabel (max rQuotient l) * coinPrice 1 + (qLabel + qQuotient + k + 3) * queryPrice) :=
  (affineProximityOracleCodec B labelCodec quotientCodec).isCostBounded_toWord _ _
    (fun _ => le_rfl)
    (isCostBounded_affineProximityRandomCheck constraint scale offset H rLabel rQuotient l point
      checkLabeling checkQuotient hlabel hquotient coinPrice queryPrice)

/-- With replies given by the codec, and proof replies fitting their caps and decoding
back to their original values, the word verifier has the typed verifier's outcome law. -/
theorem eval_run_affineProximityWordCheck
    (oracle : (q : (F ⊕ κLabel) ⊕ F ⊕ F ⊕ κQuotient) →
      ProbComp (AffineProximityOracleSpec F labelSpec quotientSpec q))
    (hlabelCap : ∀ q r, (labelCodec.encodeReply q r).length ≤ labelCap q)
    (hquotientCap : ∀ q r, (quotientCodec.encodeReply q r).length ≤ quotientCap q)
    (hlabel : ∀ q r, decodeLabel q (labelCodec.encodeReply q r) = r)
    (hquotient : ∀ q r, decodeQuotient q (quotientCodec.encodeReply q r) = r) :
    ProbComp.eval ((affineProximityWordCheck B labelCodec quotientCodec labelCap quotientCap
        decodeLabel decodeQuotient constraint scale offset H rLabel rQuotient l point
        checkLabeling checkQuotient).run
      ((affineProximityOracleCodec B labelCodec quotientCodec).functionOracle oracle)) =
    ProbComp.eval ((affineProximityRandomCheck constraint scale offset H rLabel rQuotient l point
      checkLabeling checkQuotient).run oracle) := by
  unfold affineProximityWordCheck
  apply OracleCodec.run_functionOracle_toWord
  · rintro ((x | q) | (x | (x | q))) r _
    · exact (BinaryField.length_fieldBits B r).le
    · exact hlabelCap q r
    · exact (BinaryField.length_fieldBits B r).le
    · exact (BinaryField.length_fieldBits B r).le
    · exact hquotientCap q r
  · rintro ((x | q) | (x | (x | q))) r
    · exact BinaryField.fieldOfBits_fieldBits B r
    · exact hlabel q r
    · exact BinaryField.fieldOfBits_fieldBits B r
    · exact BinaryField.fieldOfBits_fieldBits B r
    · exact hquotient q r

end Cslib.PCP
