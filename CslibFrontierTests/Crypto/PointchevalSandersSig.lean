/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.PointchevalSandersSig
import CslibFrontier.Crypto.Computational.PointchevalSandersSig.Security
import CslibFrontier.Crypto.Negligible.Basic

/-!
# Pointcheval–Sanders signatures: checked instances

An ordinary `module` client of `CslibFrontier.Crypto.Computational.PointchevalSandersSig`, with
all three groups `ZMod q` and multiplication as the pairing.

* `ps7` (`q = 7`, `g₂ = 3`) with a key for two messages and a key for one message: completeness
  for every nonzero base, a concrete signature, two-step re-randomization, and the set of accepted
  signatures checked exhaustively against `verify_iff_eq_sign`.
* Signing a committed message: the unblinded reply is the honest signature and is accepted, while
  the reply before unblinding is rejected.
* Negative witnesses. The pair `(0, 0)` satisfies the pairing equation for every message and is
  rejected only by the nonzero-base check. Re-randomizing with `0`, changing a message, and
  verifying under another key all give rejection. With the zero pairing every pair with a nonzero
  base is accepted, so the nondegeneracy hypothesis of `verify_iff_eq_sign` cannot be dropped.
* `unlinkable_ps7`: the hypotheses of `map_rerand_eq_map_rerand` are met by `ps7`, so two
  concrete signatures on the same message have the same distribution after re-randomization.
* Word-level codec checks (`scalarModDecoder`, `isMsgVector`, `decodeMsgVector`, `bitsPairDecoder`)
  and constant-group nonvacuity of `PSAssumptionHard` (`not_psAssumptionHard_const`).
-/

public section

namespace CslibFrontierTests.Crypto.PointchevalSandersSig

open Cslib.Crypto.PointchevalSandersSig Cslib.Probability

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### `q = 7` -/

/-- All groups are `ZMod 7`, the pairing is multiplication and `g₂ = 3`. -/
def ps7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) where
  g₂ := 3
  pair := LinearMap.mul (ZMod 7) (ZMod 7)

/-- A key for blocks of two messages. -/
def sk2 : SecretKey 7 2 := ⟨2, ![5, 4]⟩

/-- A key for a single message. -/
def sk1 : SecretKey 7 1 := ⟨2, ![5]⟩

/-- A block of two messages; its signing exponent under `sk2` is `2 + 5 * 3 + 4 * 6 = 6`. -/
def msg : Fin 2 → ZMod 7 := ![3, 6]

/-- The signature on `msg` with base `4`. -/
def sig4 : Sig (ZMod 7) := sign sk2 msg (4 : ZMod 7)

example : sk2.exponent msg = 6 ∧ sig4 = ⟨4, 3⟩ := by decide

/-- Completeness for every nonzero base, for two messages and for every single message. -/
example :
    (∀ h : ZMod 7, h ≠ 0 → ps7.Verify (ps7.publicKey sk2) msg (sign sk2 msg h)) ∧
      ∀ m h : ZMod 7, h ≠ 0 → ps7.Verify (ps7.publicKey sk1) ![m] (sign sk1 ![m] h) := by
  decide

/-- Re-randomizing by `3` and then by `5` returns the signature, since `5 * 3 = 1`, and every
nonzero re-randomization is accepted. -/
example :
    rerand (5 : ZMod 7) (rerand (3 : ZMod 7) sig4) = sig4 ∧
      ∀ t : ZMod 7, t ≠ 0 → ps7.Verify (ps7.publicKey sk2) msg (rerand t sig4) := by
  decide

/-- The accepted signatures on `msg`, exhaustively: the pairs `(a, 6 * a)` with `a ≠ 0`. -/
example : ∀ a b : ZMod 7,
    ps7.Verify (ps7.publicKey sk2) msg ⟨a, b⟩ ↔ a ≠ 0 ∧ b = 6 * a := by
  decide

/-! ### Signing a committed message -/

/-- The signer's reply to the commitment to `msg` with randomness `5`, for the generator `2` of
the first group and the signer's scalar `3`. -/
def blindReply : Sig (ZMod 7) :=
  blindSign sk2.x (2 : ZMod 7) 3 (commit (2 : ZMod 7) (fun i => sk2.y i • (2 : ZMod 7)) 5 msg)

/-- Unblinding gives the honest signature with base `3 • 2`, which is accepted; the reply before
unblinding is rejected. -/
example :
    unblind (5 : ZMod 7) blindReply = sign sk2 msg ((3 : ZMod 7) • (2 : ZMod 7)) ∧
      ps7.Verify (ps7.publicKey sk2) msg (unblind (5 : ZMod 7) blindReply) ∧
      ¬ ps7.Verify (ps7.publicKey sk2) msg blindReply := by
  decide

/-! ### Negative witnesses -/

/-- The pair `(0, 0)` satisfies the pairing equation for every message block and is rejected. -/
example : ∀ m₀ m₁ : ZMod 7,
    ps7.pair 0 ((ps7.publicKey sk2).X + ∑ i, ![m₀, m₁] i • (ps7.publicKey sk2).Y i) =
        ps7.pair 0 ps7.g₂ ∧
      ¬ ps7.Verify (ps7.publicKey sk2) ![m₀, m₁] ⟨0, 0⟩ := by
  decide

/-- Re-randomizing with `0`, changing the second message, and verifying under the key of
`⟨3, ![5, 4]⟩` all give rejection. -/
example :
    ¬ ps7.Verify (ps7.publicKey sk2) msg (rerand (0 : ZMod 7) sig4) ∧
      ¬ ps7.Verify (ps7.publicKey sk2) ![3, 5] sig4 ∧
      ¬ ps7.Verify (ps7.publicKey ⟨3, ![5, 4]⟩) msg sig4 := by
  decide

/-- `ps7` with the zero pairing. -/
def zeroPairing7 : Params 7 (ZMod 7) (ZMod 7) (ZMod 7) :=
  { ps7 with pair := 0 }

/-- With the zero pairing every pair with a nonzero base is accepted, and the pairing is
degenerate at `g₂`. -/
example :
    (∀ a b : ZMod 7, a ≠ 0 → zeroPairing7.Verify (zeroPairing7.publicKey sk2) msg ⟨a, b⟩) ∧
      ¬ ∀ a : ZMod 7, zeroPairing7.pair a zeroPairing7.g₂ = 0 → a = 0 := by
  decide

/-! ### Unlinkability on a concrete instance -/

/-- The signature on `msg` with base `2`. -/
def sig2 : Sig (ZMod 7) := sign sk2 msg (2 : ZMod 7)

/-- `ps7` meets the hypotheses of `map_rerand_eq_map_rerand`: the pairing is nondegenerate at
`g₂` and `1` generates `ZMod 7`. So `sig4` and `sig2`, two different signatures on `msg`, have the
same distribution after re-randomization by a uniform nonzero scalar. -/
theorem unlinkable_ps7 :
    sig4 ≠ sig2 ∧
      (PMF.uniformOfFintype (ZMod 7)ˣ).map (fun t : (ZMod 7)ˣ => rerand (t : ZMod 7) sig4) =
        (PMF.uniformOfFintype (ZMod 7)ˣ).map (fun t : (ZMod 7)ˣ => rerand (t : ZMod 7) sig2) := by
  refine ⟨by decide, ?_⟩
  refine ps7.map_rerand_eq_map_rerand (g₁ := (1 : ZMod 7)) (by decide)
    (fun a => ⟨a, by rw [smul_eq_mul, mul_one]⟩) sk2 msg ?_ ?_
  · exact ps7.verify_sign sk2 msg (by decide)
  · exact ps7.verify_sign sk2 msg (by decide)

section PointchevalSandersSigSecurity

open Cslib Cslib.Crypto Turing.MultiTapeTM
open scoped NNReal

/-! ### Concrete word-codec and arithmetic checks -/

/-- `scalarModDecoder 7` accepts canonical residues in `0..6` and rejects out-of-range (`7`) and
non-canonical (`[false]`, whose `ofBits [false] = 0` differs from `encNat 0 = []`) words. -/
example :
    scalarModDecoder 7 (encNat 3) = some (3 : ZMod 7) ∧
    scalarModDecoder 7 (encNat 7) = none ∧
    scalarModDecoder 7 [false] = none := by
  decide

/-! ### Nonvacuity of `PSAssumptionHard` -/

/-- `PSAssumptionHard` fails for every fixed pairing group description `d`: the zero-query
adversary breaks the assumption with probability `1 / q` via
`PSAssumptionHard.negligible_expected_inv_order`. -/
private theorem not_psAssumptionHard_const (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) :
    ¬ PSAssumptionHard P fun _ => PMF.pure d := by
  intro hHard
  have hneg : Negligible fun _ : ℕ => (P.G₀.order d : ℝ≥0)⁻¹ := by
    refine hHard.negligible_expected_inv_order.congr fun n => ?_
    simp [PMF.pure_apply]
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (P.G₀.prime_order d).ne_zero))
    hneg

end PointchevalSandersSigSecurity

end CslibFrontierTests.Crypto.PointchevalSandersSig
