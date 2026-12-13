/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Protocols.MPC.MaskedOT
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# The masked oblivious transfer with a key-derivation mask

Over a `PrimeOrderGroupFamily` `F` with a key-derivation function
`H : F.Desc × List Bool → List Bool`, this module instantiates the masked transfer `maskedOT` of
`CslibFrontier/Crypto/Protocols/MPC/MaskedOT.lean` with pads in the group `F.Carrier d` and values
in `List Bool`: the mask `F.kdfMask H d r m` is the xor of the word `m` with the key
`H (d, F.encode d r)` derived from the pad `r`, and the sender's pads `F.kdfPads d` are
`c₀ • g` and `c₁ • g` for independent uniform exponents. It then identifies the pad-hiding
experiments of a corrupted receiver with the key-derivation experiments `F.kdfRealGame` and
`F.kdfIdealGame` of `CslibFrontier/Crypto/Computational/ElGamal.lean` ([BonehShoup2023],
Section 11.5.2, Attack Game 11.3), run with an explicit distinguisher. This is original library
infrastructure; no cited theorem is claimed.

## What is proved

All statements are in the hybrid model with the ideal pad transfer `otWorld (F.Carrier d)`. The
first four bullets give exact concrete identifications for pads drawn with exact uniform exponents
from `ZMod (F.order d)`; the fifth relaxes the pad sampler to any sampler within `ε` of uniform;
the last two give uniform strict-PPT certificates and ideal-pad asymptotic `SecureKDF` bounds.

* `F.kdfMask H d r` is its own inverse on words of the length of the key `H (d, F.encode d r)`
  (`kdfMask_kdfMask`).
* For every setup law, family of inputs `x` and family of distinguishers `D`, the real
  key-derivation game of the explicit distinguisher `F.maskedOTReceiverToKDFDistinguisher H x D`
  *is* the experiment that gives `maskedOTPadTest` the receiver's pad and the sender's unchosen
  value masked by the other pad (`kdfRealGame_maskedOTReceiverToKDFDistinguisher`), and its ideal
  key-derivation game *is* the experiment that gives it the receiver's pad and a uniform
  `msgLen n`-bit word (`kdfIdealGame_maskedOTReceiverToKDFDistinguisher`). Neither needs a
  hypothesis.
* Hence, at fixed group parameters `d`, when the keys and the receiver's output have length
  `msgLen n`, the semi-honest advantage of `D n d` against a corrupted receiver, with the simulator
  `maskedOTReceiverSim` that fills the unchosen component with a uniform `msgLen n`-bit word,
  *equals* the key-derivation advantage of `F.maskedOTReceiverToKDFDistinguisher H x D` under the
  setup that returns `d` (`semiHonestAdvantage_kdfMaskedOT_receiver_eq_kdf`).
* For every setup law and every sampled environment `E` of the masked transfer, a program that
  either decides a bit or stops at a `Composition.RoundChallenge`, whose challenges corrupt the
  receiver: the game `Composition.roundGame` on the ideal joint distribution, under the sampled
  setup and environment, *is* `F.kdfIdealGame` of the one distinguisher
  `F.roundEnvToKDFDistinguisher H E` (`bind_roundGame_idealJoint_kdfMaskedOT_eq_kdfIdealGame`),
  and, when the keys and the receiver's outputs have length `msgLen n` on the support of the
  setup, the game on the real joint distribution *is* its `F.kdfRealGame`
  (`bind_roundGame_realJoint_kdfMaskedOT_eq_kdfRealGame`). Hence the two advantages are equal,
  with the absolute value outside the expectation over the setup and the environment
  (`advantage_bind_roundGame_kdfMaskedOT_eq_kdf`).
* When the pads are drawn by any sampler within `ε` of the exactly uniform pads against every
  test, such as pads with fair-coin exponents, the advantage between the two round games of that
  masked transfer is at most the same key-derivation advantage plus `ε + ε`
  (`advantage_bind_roundGame_kdfMaskedOT_le_kdf`).
* Uniform strict-PPT certificates (`KDFDistinguisher.IsPPT`):
  `isPPT_maskedOTReceiverToKDFDistinguisher` certifies `F.maskedOTReceiverToKDFDistinguisher H x D`
  when `H`, the input family `x`, and the distinguisher `D` (on `F.encMaskedOTReceiverGuessInput`)
  are polynomial time / uniform strict PPT; `isPPT_roundEnvToKDFDistinguisher` certifies
  `F.roundEnvToKDFDistinguisher H E.toRoundEnv` for any two-stage `E : F.MaskedOTRoundEnv`
  satisfying `E.IsPPT`.
* Ideal-pad asymptotic corollaries applying `F.SecureKDF` through those witnesses:
  `SecureKDF.negligible_kdfMaskedOT_receiver_ideal` (for deterministic group
  parameters `d : ℕ → F.Desc`) and
  `SecureKDF.negligible_roundGame_kdfMaskedOT_ideal` (for any setup law `setup`,
  with key-length and support hypotheses scoped to `(setup n).support` so `msgLen n` may grow).

## What is not proved

* No `ProtocolFamily.SemiHonestSecure` theorem is proved here, and the two asymptotic `SecureKDF`
  corollaries use the exact-uniform pad sampler `F.kdfPads` (ideal exponent sampling, not fair
  coins) in the ideal pad-transfer hybrid model `otWorld (F.Carrier d)` (#6045).
* Downstream composed round environments such as `F.padHidingEnv` and `Yao.kdfDDHDrawnTransferEnv`
  are not yet equipped with `MaskedOTRoundEnv.IsPPT` certificates (#6045).
* The pads `F.kdfPads d` are sampled with exactly uniform exponents (`ProbComp.uniform`). No
  fair-coin sampler is defined here; the fair-coin pads `F.kdfPadsProb n d` and their distance
  from `F.kdfPads d` are in `CslibFrontier/Crypto/Protocols/MPC/MaskedOT/KDFDDHProb.lean`.
* The pad transfer is ideal. Substituting a protocol for it, for one distinguisher, is
  `semiHonestAdvantage_maskedOT_compose_le_transfer` in
  `CslibFrontier/Crypto/Protocols/MPC/MaskedOT.lean`.
* The locator for [BonehShoup2023] is the one recorded in
  `CslibFrontier/Crypto/Computational/ElGamal.lean`; it was not re-verified against the source.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.kdfMask`: the xor with the key derived from a pad.
* `Cslib.Crypto.PrimeOrderGroupFamily.kdfPads`: two pads with independent uniform exponents.
* `Cslib.Crypto.PrimeOrderGroupFamily.maskedOTReceiverToKDFDistinguisher`: the reduction from a
  distinguisher of a corrupted receiver's view to a key-derivation distinguisher.
* `Cslib.Crypto.PrimeOrderGroupFamily.roundEnvToKDFDistinguisher`: the key-derivation
  distinguisher that samples an environment of the masked transfer and runs the reduction on its
  challenge.
* `Cslib.Crypto.Protocols.MPC.MaskedOTReceiverViewWords`,
  `Cslib.Crypto.Protocols.MPC.encMaskedOTReceiverViewWords`,
  `Cslib.Crypto.Protocols.MPC.encMaskedOTOutWords`,
  `Cslib.Crypto.PrimeOrderGroupFamily.maskedOTReceiverViewWords`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMaskedOTReceiverViews`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MaskedOTReceiverGuessInput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encMaskedOTReceiverGuessInput`: word encodings of a corrupted
  receiver's view, outputs, and distinguisher input in `maskedOT` over `F` with bit-string values.
* `Cslib.Crypto.Protocols.MPC.MaskedOTChallengeChoice`,
  `Cslib.Crypto.Protocols.MPC.encMaskedOTChallengeChoice`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MaskedOTRoundEnv`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MaskedOTRoundEnv.toRoundEnv`,
  `Cslib.Crypto.PrimeOrderGroupFamily.MaskedOTRoundEnv.IsPPT`: two-stage stateful round
  environments of `maskedOT` over `F` and their uniform strict-PPT predicate.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.kdfRealGame_maskedOTReceiverToKDFDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.kdfIdealGame_maskedOTReceiverToKDFDistinguisher`: the
  key-derivation games of the reduction are the two pad-hiding experiments.
* `Cslib.Crypto.PrimeOrderGroupFamily.semiHonestAdvantage_kdfMaskedOT_receiver_eq_kdf`: at fixed
  group parameters, the advantage against a corrupted receiver is the key-derivation advantage of
  the reduction.
* `Cslib.Crypto.PrimeOrderGroupFamily.bind_roundGame_idealJoint_kdfMaskedOT_eq_kdfIdealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.bind_roundGame_realJoint_kdfMaskedOT_eq_kdfRealGame`: under
  a sampled setup, the two round games of a sampled environment are the key-derivation games of
  `roundEnvToKDFDistinguisher`.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_roundGame_kdfMaskedOT_eq_kdf`: hence the
  round-game advantage of the environment is the key-derivation advantage of that distinguisher.
* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_bind_roundGame_kdfMaskedOT_le_kdf`: with pads drawn
  by a sampler within `ε` of the exactly uniform pads, such as pads with fair-coin exponents, the
  round-game advantage is at most that key-derivation advantage plus `ε + ε`.
* `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_maskedOTReceiverToKDFDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_roundEnvToKDFDistinguisher`: uniform strict-PPT
  certificates for both key-derivation distinguishers.
* `Cslib.Crypto.PrimeOrderGroupFamily.SecureKDF.negligible_kdfMaskedOT_receiver_ideal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SecureKDF.negligible_roundGame_kdfMaskedOT_ideal`:
  ideal-pad asymptotic negligibility bounds under `F.SecureKDF`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.5.2 (Attack Game 11.3), as formalized by `kdfRealGame`
  and `kdfIdealGame`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Crypto.Protocols.MPC
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-! ### The mask, the pads and the reduction -/

/-- The key-derivation mask at group parameters `d`: `F.kdfMask H d r m` is the xor
`Cslib.BitString.listXor key.length [key, m]` of the word `m` with the key
`key = H (d, F.encode d r)` derived from the pad `r`, at the width of the key. On words of that
length it is its own inverse (`kdfMask_kdfMask`). -/
@[expose] def kdfMask (H : F.Desc × List Bool → List Bool) (d : F.Desc) :
    F.Carrier d → List Bool → List Bool :=
  fun r m => Cslib.BitString.listXor (H (d, F.encode d r)).length [H (d, F.encode d r), m]

/-- Masking twice with the key derived from the same pad recovers a word of the key's length. -/
theorem kdfMask_kdfMask (H : F.Desc × List Bool → List Bool) (d : F.Desc) (r : F.Carrier d)
    {m : List Bool} (hm : m.length = (H (d, F.encode d r)).length) :
    F.kdfMask H d r (F.kdfMask H d r m) = m :=
  Cslib.BitString.listXor_pair_self_left_of_length _ hm

/-- The sender's pads at group parameters `d`: `c₀ • g` and `c₁ • g` for the generator `g` and
independent uniform exponents `c₀, c₁ : ZMod (F.order d)`. -/
@[expose] noncomputable def kdfPads (d : F.Desc) : ProbComp (F.Carrier d × F.Carrier d) := do
  let c₀ ← ProbComp.uniform (ZMod (F.order d))
  let c₁ ← ProbComp.uniform (ZMod (F.order d))
  return (c₀ • F.generator d, c₁ • F.generator d)

/-- **The reduction from a corrupted receiver's distinguisher to a key-derivation
distinguisher.** Given the group parameters `d`, a group element `u` and a candidate key `key`
(its second group element is ignored), it runs the pad test `maskedOTPadTest` of the inputs
`x n d` and the distinguisher `D n d` with `u` as the receiver's pad and, as the candidate for
the masked unchosen value, the sender's unchosen value xored with `key` via
`Cslib.BitString.listXor key.length [key, _]`. -/
@[expose] def maskedOTReceiverToKDFDistinguisher (H : F.Desc × List Bool → List Bool)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → OTIn (List Bool) i)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)) i) ×
        ((i : Fin 2) → OTOut (List Bool) i) → ProbComp Bool) :
    F.KDFDistinguisher :=
  fun n d u _ key =>
    let σ : Bool := x n d 1
    maskedOTPadTest (F.kdfMask H d) (x n d) (D n d) u
      (Cslib.BitString.listXor key.length [key, if σ then (x n d 0).1 else (x n d 0).2])

/-! ### The key-derivation games of the reduction -/

/-- At fixed group parameters, the pad test on a uniform pad and the xor of a uniform key with the
sender's unchosen value is the ideal pad-hiding experiment. -/
private theorem bind_eval_maskedOTPadTest_uniformList (H : F.Desc × List Bool → List Bool)
    (len : ℕ) (d : F.Desc) (x : (i : Fin 2) → OTIn (List Bool) i)
    (D : ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)) i) ×
      ((i : Fin 2) → OTOut (List Bool) i) → ProbComp Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun _ =>
        (Cslib.BitString.uniformList len).bind fun key =>
          ProbComp.eval (
            let σ : Bool := x 1
            maskedOTPadTest (F.kdfMask H d) x D (a • F.generator d)
              (Cslib.BitString.listXor key.length [key, if σ then (x 0).1 else (x 0).2]))) =
      ProbComp.eval (do
        let r ← F.kdfPads d
        let u ← Cslib.BitString.sampleList len
        let σ : Bool := x 1
        maskedOTPadTest (F.kdfMask H d) x D (if σ then r.2 else r.1) u) := by
  simp only [kdfPads, pmf_norm, ProbComp.eval_uniform, Cslib.BitString.eval_sampleList]
  cases hσ : (x 1 : Bool) <;> simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const] <;>
    · peel_binds a
      simpa only [pmf_norm] using congrArg (·.bind fun u => ProbComp.eval
        (maskedOTPadTest (F.kdfMask H d) x D (a • F.generator d) u))
        (Cslib.BitString.uniformList_map_listXor_length len _)

/-- At fixed group parameters, the pad test on a uniform pad and the xor of the key derived from
an independent uniform pad with the sender's unchosen value is the real pad-hiding experiment. -/
private theorem bind_eval_maskedOTPadTest_key (H : F.Desc × List Bool → List Bool)
    (d : F.Desc) (x : (i : Fin 2) → OTIn (List Bool) i)
    (D : ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)) i) ×
      ((i : Fin 2) → OTOut (List Bool) i) → ProbComp Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun _ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun c =>
          ProbComp.eval (
            let σ : Bool := x 1
            maskedOTPadTest (F.kdfMask H d) x D (a • F.generator d)
              (Cslib.BitString.listXor (H (d, F.encode d (c • F.generator d))).length
                [H (d, F.encode d (c • F.generator d)), if σ then (x 0).1 else (x 0).2]))) =
      ProbComp.eval (do
        let r ← F.kdfPads d
        let σ : Bool := x 1
        maskedOTPadTest (F.kdfMask H d) x D (if σ then r.2 else r.1)
          (if σ then F.kdfMask H d r.1 (x 0).1 else F.kdfMask H d r.2 (x 0).2)) := by
  simp only [kdfPads, pmf_norm, ProbComp.eval_uniform]
  cases hσ : (x 1 : Bool) <;> simp only [Bool.false_eq_true, ↓reduceIte, PMF.bind_const, kdfMask]
  pmf_swap

/-- **The real key-derivation game of the reduction is the real pad-hiding experiment.** For
every setup law, `F.kdfRealGame` run with `F.maskedOTReceiverToKDFDistinguisher H x D` draws
`d ← setup n` and the pads `r ← F.kdfPads d`, and gives the pad test the receiver's pad and the
sender's unchosen value masked by the other pad: at each `d` this is the second experiment of
`semiHonestAdvantage_maskedOT_receiver_eq` for `F.kdfMask H d` and `F.kdfPads d`. The receiver's
pad plays the role of the first group element of the key-derivation game and the other pad that
of the element the key is derived from. -/
theorem kdfRealGame_maskedOTReceiverToKDFDistinguisher (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → OTIn (List Bool) i)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)) i) ×
        ((i : Fin 2) → OTOut (List Bool) i) → ProbComp Bool) (n : ℕ) :
    F.kdfRealGame setup H (F.maskedOTReceiverToKDFDistinguisher H x D) n =
      (do
        let d ← setup n
        ProbComp.eval (do
          let r ← F.kdfPads d
          let σ : Bool := x n d 1
          maskedOTPadTest (F.kdfMask H d) (x n d) (D n d) (if σ then r.2 else r.1)
            (if σ then F.kdfMask H d r.1 (x n d 0).1 else F.kdfMask H d r.2 (x n d 0).2)) :
        Game) := by
  simp only [kdfRealGame, maskedOTReceiverToKDFDistinguisher, PMF.monad_bind_eq_bind]
  exact congrArg (PMF.bind _) (funext fun d =>
    F.bind_eval_maskedOTPadTest_key H d (x n d) (D n d))

/-- **The ideal key-derivation game of the reduction is the ideal pad-hiding experiment.** For
every setup law, `F.kdfIdealGame` run with `F.maskedOTReceiverToKDFDistinguisher H x D` draws
`d ← setup n`, the pads `r ← F.kdfPads d` and a uniform `msgLen n`-bit word, and gives the pad
test the receiver's pad and that word: at each `d` this is the first experiment of
`semiHonestAdvantage_maskedOT_receiver_eq` for `F.kdfMask H d`, `F.kdfPads d` and the sampler
`Cslib.BitString.sampleList (msgLen n)`. The xor of a uniform key with the sender's unchosen
value is uniform, whatever the length of that value. -/
theorem kdfIdealGame_maskedOTReceiverToKDFDistinguisher (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → OTIn (List Bool) i)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)) i) ×
        ((i : Fin 2) → OTOut (List Bool) i) → ProbComp Bool) (n : ℕ) :
    F.kdfIdealGame setup msgLen (F.maskedOTReceiverToKDFDistinguisher H x D) n =
      (do
        let d ← setup n
        ProbComp.eval (do
          let r ← F.kdfPads d
          let u ← Cslib.BitString.sampleList (msgLen n)
          let σ : Bool := x n d 1
          maskedOTPadTest (F.kdfMask H d) (x n d) (D n d) (if σ then r.2 else r.1) u) :
        Game) := by
  simp only [kdfIdealGame, maskedOTReceiverToKDFDistinguisher, PMF.monad_bind_eq_bind]
  exact congrArg (PMF.bind _) (funext fun d =>
    F.bind_eval_maskedOTPadTest_uniformList H (msgLen n) d (x n d) (D n d))

/-! ### A corrupted receiver at fixed group parameters -/

/-- Concrete per-instance step toward #6045 criterion 2, not an asymptotic security theorem; see
`isPPT_maskedOTReceiverToKDFDistinguisher` and `SecureKDF.negligible_kdfMaskedOT_receiver_ideal`
for the uniform strict-PPT witness and ideal-pad asymptotic consequence. At fixed group parameters
`d` and security parameter `n`, when every key `H (d, F.encode d r)` and the receiver's output (the
sender's chosen value) have length `msgLen n`, the semi-honest advantage of `D n d` against
`maskedOT` with the key-derivation mask `F.kdfMask H d` and the pads `F.kdfPads d`, with the ideal
pad transfer, for the corrupted receiver `{1}` and the simulator that fills the unchosen component
with a uniform `msgLen n`-bit word, *equals* the advantage of the explicit key-derivation
distinguisher `F.maskedOTReceiverToKDFDistinguisher H x D` between `F.kdfIdealGame` and
`F.kdfRealGame` under the setup that returns `d`. Nothing is assumed about the reduction, and the
right-hand side is not bounded here. -/
theorem semiHonestAdvantage_kdfMaskedOT_receiver_eq_kdf (H : F.Desc × List Bool → List Bool)
    (msgLen : ℕ → ℕ)
    (x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → OTIn (List Bool) i)
    (D : (n : ℕ) → (d : F.Desc) →
      ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)) i) ×
        ((i : Fin 2) → OTOut (List Bool) i) → ProbComp Bool) (n : ℕ) (d : F.Desc)
    (hH : ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hout : (otOutputs (x n d) 1 : List Bool).length = msgLen n) :
    semiHonestAdvantage (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPads d))
        (otWorld (F.Carrier d)) (otFunctionality (List Bool)) {1}
        (maskedOTReceiverSim (F.kdfMask H d) (F.kdfPads d)
          (Cslib.BitString.sampleList (msgLen n))) (x n d) (D n d) =
      Game.advantage
        (F.kdfIdealGame (fun _ => PMF.pure d) msgLen
          (F.maskedOTReceiverToKDFDistinguisher H x D) n)
        (F.kdfRealGame (fun _ => PMF.pure d) H
          (F.maskedOTReceiverToKDFDistinguisher H x D) n) := by
  rw [semiHonestAdvantage_maskedOT_receiver_eq (F.kdfMask H d) (F.kdfMask H d) (F.kdfPads d)
      (Cslib.BitString.sampleList (msgLen n)) (x n d)
      (fun r => F.kdfMask_kdfMask H d r (hout.trans (hH r).symm)) (D n d),
    F.kdfIdealGame_maskedOTReceiverToKDFDistinguisher,
    F.kdfRealGame_maskedOTReceiverToKDFDistinguisher]
  simp only [PMF.monad_bind_eq_bind, PMF.pure_bind]

/-! ### The key-derivation games of a sampled environment -/

section RoundEnv

open Cslib.Crypto.Protocols.MPC.Composition

/-- **The key-derivation distinguisher of a sampled environment of the masked transfer.** Step
toward #6045; original bookkeeping, not a cited construction. For a two-stage environment
`E : F.MaskedOTRoundEnv`, `isPPT_roundEnvToKDFDistinguisher` certifies
`(F.roundEnvToKDFDistinguisher H E.toRoundEnv).IsPPT`. Given the group parameters `d`, a group
element `u` and a candidate key `key` (its second group element is ignored), it samples the
environment `E n d`. If the environment has already decided a bit, it returns that bit. If the
environment stops at a challenged transfer `c` whose corrupted slots are the receiver `{1}`, it
runs the pad test `maskedOTPadTest` of the query `c.query` and the guessing stage `c.guess` with
`u` as the receiver's pad and, as the candidate for the masked unchosen value, the sender's
unchosen value xored with `key` via `Cslib.BitString.listXor key.length [key, _]`: the program
`F.maskedOTReceiverToKDFDistinguisher` on the sampled challenge. On every other coalition it
returns `false`. -/
@[expose] def roundEnvToKDFDistinguisher (H : F.Desc × List Bool → List Bool)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => maskedOTSchedule (F.Carrier d) (List Bool))
      (fun _ => MaskedOTCoins (F.Carrier d)))) : F.KDFDistinguisher :=
  fun n d u _ key => do
    match ← E n d with
    | .inl b => pure b
    | .inr c =>
      if h : c.coalition = ({1} : Finset (Fin 2)) then
        let σ : Bool := c.query 1
        maskedOTPadTest (F.kdfMask H d) c.query
          (fun r => c.guess (fun s => r.1 ⟨s.val, h ▸ s.property⟩, r.2)) u
          (Cslib.BitString.listXor key.length [key, if σ then (c.query 0).1 else (c.query 0).2])
      else pure false

/-- **The ideal round game of a sampled environment is its ideal key-derivation game.** Step
toward #6045; original bookkeeping, not a cited result. Draw `d ← setup n` and a challenge from
the environment `E n d`, and play `Composition.roundGame` on the ideal joint distribution of the
single transfer `otWorld (List Bool)` with the simulators `Sm d`. When `Sm d {1}` is
`maskedOTReceiverSim` with the key-derivation mask `F.kdfMask H d`, the pads `F.kdfPads d`
(exactly uniform exponents, not fair coins) and a uniform `msgLen n`-bit word in the unchosen
component, and every challenge of the environment corrupts the receiver `{1}`, this game *is*
`F.kdfIdealGame setup msgLen` of the one distinguisher `F.roundEnvToKDFDistinguisher H E`. No
length hypothesis is needed, and no efficiency of the distinguisher is claimed. -/
theorem bind_roundGame_idealJoint_kdfMaskedOT_eq_kdfIdealGame (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ)
    (Sm : (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ d, Sm d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPads d)
      (Cslib.BitString.sampleList (msgLen n)))
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => maskedOTSchedule (F.Carrier d) (List Bool))
      (fun _ => MaskedOTCoins (F.Carrier d))))
    (hE : ∀ d ∈ (setup n).support, ∀ c, Sum.inr c ∈ (ProbComp.eval (E n d)).support →
      c.coalition = ({1} : Finset (Fin 2))) :
    ((setup n).bind fun d => (ProbComp.eval (E n d)).bind
      (roundGame fun op J q =>
        ProbComp.eval (idealJoint (otWorld (List Bool) op) J (Sm d J) q))) =
      F.kdfIdealGame setup msgLen (F.roundEnvToKDFDistinguisher H E) n := by
  simp only [kdfIdealGame, roundEnvToKDFDistinguisher, pmf_norm]
  peel_binds d e
  rcases e with _ | ⟨_, J, q, g⟩
  · simp only [roundGame, Sum.elim_inl, pmf_norm, PMF.bind_const]
  · obtain rfl : J = ({1} : Finset (Fin 2)) := hE d d_mem _ e_mem
    simp only [roundGame, Sum.elim_inr, hSm d, ↓reduceDIte]
    exact (bind_eval_idealJoint_maskedOT_receiver _ _ _ q g).trans
      (F.bind_eval_maskedOTPadTest_uniformList H (msgLen n) d q g).symm

/-- **The real round game of a sampled environment is its real key-derivation game.** Step toward
#6045; original bookkeeping, not a cited result. Draw `d ← setup n` and a challenge from the
environment `E n d`, and play `Composition.roundGame` on the real joint distribution of `maskedOT`
with the key-derivation mask `F.kdfMask H d` and the pads `F.kdfPads d` (exactly uniform
exponents, not fair coins), with the ideal pad transfer `otWorld (F.Carrier d)`. When, for every
`d` in the support of the setup, every key `H (d, F.encode d r)` has length `msgLen n` and every
challenge of the environment corrupts the receiver `{1}` and has a receiver's output of length
`msgLen n`, this game *is* `F.kdfRealGame setup H` of the one distinguisher
`F.roundEnvToKDFDistinguisher H E`. No efficiency of the distinguisher is claimed. -/
theorem bind_roundGame_realJoint_kdfMaskedOT_eq_kdfRealGame (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ)
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => maskedOTSchedule (F.Carrier d) (List Bool))
      (fun _ => MaskedOTCoins (F.Carrier d))))
    (hH : ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hE : ∀ d ∈ (setup n).support, ∀ c, Sum.inr c ∈ (ProbComp.eval (E n d)).support →
      c.coalition = ({1} : Finset (Fin 2)) ∧
        (otOutputs (M := List Bool) c.query 1 : List Bool).length = msgLen n) :
    ((setup n).bind fun d => (ProbComp.eval (E n d)).bind
      (roundGame fun _ J q =>
        (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPads d)).realJoint
          (otWorld (F.Carrier d)) J q)) =
      F.kdfRealGame setup H (F.roundEnvToKDFDistinguisher H E) n := by
  simp only [kdfRealGame, roundEnvToKDFDistinguisher, pmf_norm]
  peel_binds d e
  rcases e with _ | ⟨_, J, q, g⟩
  · simp only [roundGame, Sum.elim_inl, pmf_norm, PMF.bind_const]
  · obtain ⟨rfl, hout⟩ := hE d d_mem _ e_mem
    simp only [roundGame, Sum.elim_inr, ↓reduceDIte]
    exact (bind_realJoint_maskedOT_receiver _ _ _ q
      (fun r => F.kdfMask_kdfMask H d r (hout.trans (hH d d_mem r).symm)) g).trans
      (F.bind_eval_maskedOTPadTest_key H d q g).symm

/-- **The round-game advantage of a sampled environment is its key-derivation advantage.** Step
toward #6045; original bookkeeping, not a cited result and not a security theorem: the right-hand
side is not bounded, and no efficiency of `F.roundEnvToKDFDistinguisher H E` is claimed. Under the
hypotheses of `bind_roundGame_idealJoint_kdfMaskedOT_eq_kdfIdealGame` and
`bind_roundGame_realJoint_kdfMaskedOT_eq_kdfRealGame`, the advantage between the ideal and the
real round game of the masked transfer with the ideal pad transfer, under the sampled setup and
the sampled environment `E`, *equals* the advantage of the one distinguisher
`F.roundEnvToKDFDistinguisher H E` between `F.kdfIdealGame setup msgLen` and
`F.kdfRealGame setup H`. The absolute value is outside the expectation over the setup and the
environment on both sides. -/
theorem advantage_bind_roundGame_kdfMaskedOT_eq_kdf (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ)
    (Sm : (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ d, Sm d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPads d)
      (Cslib.BitString.sampleList (msgLen n)))
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => maskedOTSchedule (F.Carrier d) (List Bool))
      (fun _ => MaskedOTCoins (F.Carrier d))))
    (hH : ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hE : ∀ d ∈ (setup n).support, ∀ c, Sum.inr c ∈ (ProbComp.eval (E n d)).support →
      c.coalition = ({1} : Finset (Fin 2)) ∧
        (otOutputs (M := List Bool) c.query 1 : List Bool).length = msgLen n) :
    Game.advantage
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind
          (roundGame fun op J q =>
            ProbComp.eval (idealJoint (otWorld (List Bool) op) J (Sm d J) q)))
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind
          (roundGame fun _ J q =>
            (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPads d)).realJoint
              (otWorld (F.Carrier d)) J q)) =
      Game.advantage (F.kdfIdealGame setup msgLen (F.roundEnvToKDFDistinguisher H E) n)
        (F.kdfRealGame setup H (F.roundEnvToKDFDistinguisher H E) n) :=
  congrArg₂ Game.advantage
    (F.bind_roundGame_idealJoint_kdfMaskedOT_eq_kdfIdealGame setup H msgLen n Sm hSm E
      fun d hd c hc => (hE d hd c hc).1)
    (F.bind_roundGame_realJoint_kdfMaskedOT_eq_kdfRealGame setup H msgLen n E hH hE)

/-- A sampler that every challenged game draws first can be replaced under the environment: if
`p` and `p'` are within `ε` against every test, and on every challenge `c` of the environment `e`
the games `A c` and `B c` draw from `p` and from `p'` and then continue in the same way, the two
games after `e` are within `ε`. -/
private theorem advantage_bind_elim_le_of_exists_bind {C R : Type} (e : PMF (Bool ⊕ C))
    (p p' : PMF R) {ε : ℝ≥0} (hp : ∀ k : R → Game, Game.advantage (p.bind k) (p'.bind k) ≤ ε)
    (A B : C → Game)
    (h : ∀ c, Sum.inr c ∈ e.support → ∃ K : R → Game, A c = p.bind K ∧ B c = p'.bind K) :
    Game.advantage (e.bind (Sum.elim PMF.pure A)) (e.bind (Sum.elim PMF.pure B)) ≤ ε := by
  classical
  have h' : ∀ c, ∃ K : R → Game, Sum.inr c ∈ e.support → A c = p.bind K ∧ B c = p'.bind K :=
    fun c =>
      if hc : Sum.inr c ∈ e.support then
        let ⟨K, hK⟩ := h c hc
        ⟨K, fun _ => hK⟩
      else ⟨fun _ => PMF.pure false, fun hc' => absurd hc' hc⟩
  choose K hK using h'
  have hpull {X : C → Game} {q : PMF R} (hq : ∀ c, Sum.inr c ∈ e.support → X c = q.bind (K c)) :
      e.bind (Sum.elim PMF.pure X) = q.bind fun r => e.bind (Sum.elim PMF.pure fun c => K c r) :=
    (PMF.bind_congr_on_support e _ (fun z => q.bind fun r => Sum.elim PMF.pure (fun c => K c r) z)
      fun | .inl _, _ => (PMF.bind_const _ _).symm | .inr c, hz => hq c hz).trans
      (PMF.bind_comm e q _)
  rw [hpull fun c hc => (hK c hc).1, hpull fun c hc => (hK c hc).2]
  exact hp _

/-- **The round-game advantage of a sampled environment with pads close to uniform.** Step toward
#6045; original bookkeeping, not a cited result and not a security theorem: the right-hand side is
not bounded, and no efficiency of `F.roundEnvToKDFDistinguisher H E` is claimed. Let the pads of
the masked transfer be drawn by any sampler `samplePads d` that is within `ε` of the exactly
uniform pads `F.kdfPads d` against every test, such as pads with fair-coin exponents. When, at
every group description `d` that `setup n` can draw, every key `H (d, F.encode d r)` has length
`msgLen n` and every challenge of the environment corrupts the receiver `{1}` and has a receiver's
output of length `msgLen n`, and the simulator for the receiver
is `maskedOTReceiverSim` with these pads and a uniform `msgLen n`-bit word, the advantage between
the ideal and the real round game of the masked transfer with the ideal pad transfer, under the
sampled setup and the sampled environment `E`, is at most the advantage of the one distinguisher
`F.roundEnvToKDFDistinguisher H E` between `F.kdfIdealGame setup msgLen` and
`F.kdfRealGame setup H`, plus `ε` for the pads of each of the two games. The two absolute values
of the statement are outside the expectation over the setup and the environment; the two
replacements of the pads are statistical. -/
theorem advantage_bind_roundGame_kdfMaskedOT_le_kdf (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (msgLen : ℕ → ℕ) (n : ℕ)
    (samplePads : (d : F.Desc) → ProbComp (F.Carrier d × F.Carrier d)) {ε : ℝ≥0}
    (hpads : ∀ d (k : F.Carrier d × F.Carrier d → Game),
      Game.advantage ((ProbComp.eval (samplePads d)).bind k)
        ((ProbComp.eval (F.kdfPads d)).bind k) ≤ ε)
    (Sm : (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ d, Sm d {1} = maskedOTReceiverSim (F.kdfMask H d) (samplePads d)
      (Cslib.BitString.sampleList (msgLen n)))
    (E : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => maskedOTSchedule (F.Carrier d) (List Bool))
      (fun _ => MaskedOTCoins (F.Carrier d))))
    (hH : ∀ d ∈ (setup n).support, ∀ r : F.Carrier d, (H (d, F.encode d r)).length = msgLen n)
    (hE : ∀ d ∈ (setup n).support, ∀ c, Sum.inr c ∈ (ProbComp.eval (E n d)).support →
      c.coalition = ({1} : Finset (Fin 2)) ∧
        (otOutputs (M := List Bool) c.query 1 : List Bool).length = msgLen n) :
    Game.advantage
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind
          (roundGame fun op J q =>
            ProbComp.eval (idealJoint (otWorld (List Bool) op) J (Sm d J) q)))
        ((setup n).bind fun d => (ProbComp.eval (E n d)).bind
          (roundGame fun _ J q =>
            (maskedOT (F.kdfMask H d) (F.kdfMask H d) (samplePads d)).realJoint
              (otWorld (F.Carrier d)) J q)) ≤
      Game.advantage (F.kdfIdealGame setup msgLen (F.roundEnvToKDFDistinguisher H E) n)
        (F.kdfRealGame setup H (F.roundEnvToKDFDistinguisher H E) n) + (ε + ε) := by
  let Sm₀ (d : F.Desc) := Function.update (Sm d) {1}
    (maskedOTReceiverSim (F.kdfMask H d) (F.kdfPads d) (Cslib.BitString.sampleList (msgLen n)))
  have hSm₀ (d : F.Desc) : Sm₀ d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPads d)
      (Cslib.BitString.sampleList (msgLen n)) := Function.update_self ..
  have hkdf := F.advantage_bind_roundGame_kdfMaskedOT_eq_kdf setup H msgLen n Sm₀ hSm₀ E hH hE
  game_trans
    [(setup n).bind fun d => (ProbComp.eval (E n d)).bind (roundGame fun op J q =>
       ProbComp.eval (idealJoint (otWorld (List Bool) op) J (Sm₀ d J) q)),
     (setup n).bind fun d => (ProbComp.eval (E n d)).bind (roundGame fun _ J q =>
       (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPads d)).realJoint
         (otWorld (F.Carrier d)) J q)]
    using [_, hkdf.le, _]
  · peel_binds d
    refine advantage_bind_elim_le_of_exists_bind _ _ _ (hpads d) _ _ fun ⟨_, J, q, g⟩ hc => ?_
    obtain rfl : J = ({1} : Finset (Fin 2)) := (hE d d_mem _ hc).1
    dsimp only
    rw [hSm d, hSm₀ d]
    exact ⟨_, (bind_eval_idealJoint_maskedOT_receiver _ _ _ q g).trans (ProbComp.eval_bind _ _),
      (bind_eval_idealJoint_maskedOT_receiver _ _ _ q g).trans (ProbComp.eval_bind _ _)⟩
  · peel_binds d
    refine (Game.advantage_comm _ _).trans_le
      (advantage_bind_elim_le_of_exists_bind _ _ _ (hpads d) _ _ fun ⟨_, J, q, g⟩ hc => ?_)
    obtain ⟨rfl, hout⟩ := hE d d_mem _ hc
    have hmask (r : F.Carrier d) := F.kdfMask_kdfMask H d r (hout.trans (hH d d_mem r).symm)
    exact ⟨_, (bind_realJoint_maskedOT_receiver _ _ (samplePads d) q hmask g).trans
        (ProbComp.eval_bind _ _),
      (bind_realJoint_maskedOT_receiver _ _ (F.kdfPads d) q hmask g).trans
        (ProbComp.eval_bind _ _)⟩
  · exact le_of_eq (by ring)

end RoundEnv

end Cslib.Crypto.PrimeOrderGroupFamily

/-! ### Word encodings and two-stage round environments -/

namespace Cslib.Crypto.Protocols.MPC

open Turing.MultiTapeTM

/-- The words of a corrupted receiver's view in `maskedOT` with group-element pads and bit-string
values: its choice bit `σ`, the word `F.encode d r` of the pad returned by the pad transfer, and
the two components of the sender's masked message. -/
structure MaskedOTReceiverViewWords where
  /-- The receiver's choice bit `σ`. -/
  choiceBit : Bool
  /-- The encoded pad obtained from the pad transfer. -/
  pad : List Bool
  /-- The first component of the sender's masked message. -/
  message₀ : List Bool
  /-- The second component of the sender's masked message. -/
  message₁ : List Bool

/-- The encoding of a masked-OT receiver's view words: each field in turn, all but the last
framed. -/
enc_structure encMaskedOTReceiverViewWords : MaskedOTReceiverViewWords where
  choiceBit : encBool, pad : encBits, message₀ : encBits, message₁ : encBits

/-- A paused challenge emitted by a two-stage round environment of `maskedOT` with bit-string
values: membership flags for the corrupted coalition in `Fin 2`, the sender's two input words, the
receiver's choice bit, and the saved state word passed to the guessing stage. -/
structure MaskedOTChallengeChoice where
  /-- Whether party `0` (the sender) is corrupted. -/
  corruptSender : Bool
  /-- Whether party `1` (the receiver) is corrupted. -/
  corruptReceiver : Bool
  /-- The sender's first input word `m₀`. -/
  message₀ : List Bool
  /-- The sender's second input word `m₁`. -/
  message₁ : List Bool
  /-- The receiver's choice bit `σ`. -/
  choiceBit : Bool
  /-- The saved state word passed to the guessing stage. -/
  state : List Bool

/-- The encoding of a paused masked-OT challenge: each field in turn, all but the last framed. -/
enc_structure encMaskedOTChallengeChoice : MaskedOTChallengeChoice where
  corruptSender : encBool, corruptReceiver : encBool, message₀ : encBits, message₁ : encBits,
  choiceBit : encBool, state : encBits

/-- The corrupted coalition encoded by `ch.corruptSender` and `ch.corruptReceiver`. -/
@[expose] def MaskedOTChallengeChoice.coalition (ch : MaskedOTChallengeChoice) : Finset (Fin 2) :=
  Finset.univ.filter fun i =>
    Fin.cases (motive := fun _ => Bool) ch.corruptSender (fun _ => ch.corruptReceiver) i

/-- `ch.coalition` is the corrupted-receiver singleton `{1}` iff `corruptSender` is `false` and
`corruptReceiver` is `true`. -/
theorem MaskedOTChallengeChoice.coalition_eq_receiver_iff (ch : MaskedOTChallengeChoice) :
    ch.coalition = ({1} : Finset (Fin 2)) ↔
      ch.corruptSender = false ∧ ch.corruptReceiver = true := by
  cases ch with
  | mk cs cr _ _ _ _ => cases cs <;> cases cr <;> simp only [MaskedOTChallengeChoice.coalition] <;>
      decide

/-- The oblivious-transfer input tuple carried by a paused challenge `ch`. -/
@[expose] def MaskedOTChallengeChoice.query (ch : MaskedOTChallengeChoice) :
    (s : Fin 2) → OTIn (List Bool) s :=
  Fin.cases (motive := fun s => OTIn (List Bool) s) (ch.message₀, ch.message₁)
    (fun _ => ch.choiceBit)

/-- Encoding of both parties' bit-string oblivious-transfer outputs as the receiver's output word
(the sender's output is `()`). -/
@[expose] def encMaskedOTOutWords : ((i : Fin 2) → OTOut (List Bool) i) ↪ List Bool where
  toFun o := o 1
  inj' _ _ h := funext fun i => by
    fin_cases i
    · rfl
    · exact h

end Cslib.Crypto.Protocols.MPC

/-! ### Uniform strict-PPT certificates and ideal-pad asymptotic bounds -/

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib Cslib.Probability Cslib.Crypto.Protocols.MPC Turing.MultiTapeTM
open Cslib.Crypto.Protocols.MPC.Composition
open scoped NNReal

variable (F : PrimeOrderGroupFamily)

/-- The words of a corrupted receiver's view in `maskedOT` over `F.Carrier d` with bit-string
values: its choice bit, the `F.encode d` word of the pad from the pad transfer, and the two
components of the sender's masked message. -/
@[expose] def maskedOTReceiverViewWords (d : F.Desc)
    (view : PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
      (maskedOTSchedule (F.Carrier d) (List Bool)) 1) : MaskedOTReceiverViewWords :=
  let (ans, msg, _) := view.received
  let (c₀, c₁) := msg rfl
  ⟨view.input, F.encode d (ans 1 rfl), c₀, c₁⟩

/-- The receiver view words determine the receiver's `PartyView` in `maskedOT`. -/
theorem maskedOTReceiverViewWords_injective (d : F.Desc) :
    Function.Injective (F.maskedOTReceiverViewWords d) := by
  rintro ⟨σ, ⟨⟩, ⟨ans, msg, ⟨⟩⟩⟩ ⟨σ', ⟨⟩, ⟨ans', msg', ⟨⟩⟩⟩ h
  injection h with hσ hpad hc₀ hc₁
  refine PartyView.ext hσ rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact Round.received_oracle_ext fun s hs => by
      obtain rfl : s = 1 := hs
      exact F.encode_injective d hpad
  · exact Round.received_message_ext fun _ => Prod.ext hc₀ hc₁

/-- Encoding of a singleton corrupted-receiver view tuple in `maskedOT` over `F.Carrier d` with
bit-string values via `encMaskedOTReceiverViewWords`. -/
@[expose] def encMaskedOTReceiverViews (d : F.Desc) :
    ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
      (maskedOTSchedule (F.Carrier d) (List Bool)) i) ↪ List Bool where
  toFun v := encMaskedOTReceiverViewWords
    (F.maskedOTReceiverViewWords d (v ⟨1, Finset.mem_singleton_self 1⟩))
  inj' _ _ h := funext fun ⟨j, hj⟩ => by
    obtain rfl := Finset.mem_singleton.mp hj
    exact F.maskedOTReceiverViewWords_injective d (encMaskedOTReceiverViewWords.injective h)

/-- The input passed to a corrupted-receiver distinguisher for `maskedOT` over `F` with bit-string
values: the unary security parameter, the group parameters `d`, a state word (empty for a stateless
distinguisher), the receiver's view tuple, and both parties' outputs. -/
structure MaskedOTReceiverGuessInput where
  /-- The security parameter, encoded in unary. -/
  secParam : ℕ
  /-- The group parameters. -/
  desc : F.Desc
  /-- The auxiliary state word saved before the challenge. -/
  state : List Bool
  /-- The corrupted receiver's view tuple. -/
  views : (i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool))
    (MaskedOTCoins (F.Carrier desc)) (maskedOTSchedule (F.Carrier desc) (List Bool)) i
  /-- Both parties' outputs. -/
  outputs : (i : Fin 2) → OTOut (List Bool) i

/-- The encoding of `MaskedOTReceiverGuessInput`: unary security parameter, group parameters, state
word, receiver view words (`F.encMaskedOTReceiverViews`), and receiver output word
(`encMaskedOTOutWords`), each framed except the last. -/
enc_structure encMaskedOTReceiverGuessInput (F : PrimeOrderGroupFamily) :
    MaskedOTReceiverGuessInput F where
  secParam : encUnary, desc : F.encDesc, state : encBits,
  views : (F.encMaskedOTReceiverViews desc) using (F.encMaskedOTReceiverViews desc).injective,
  outputs : encMaskedOTOutWords using encMaskedOTOutWords.injective

/-- A two-stage stateful round environment for `maskedOT` over `F` with bit-string values:
`choose n d` either decides a bit (`.inl b`) or pauses at a challenged transfer with a saved state
word (`.inr ch`), and `guess n d state r` finishes a receiver-corrupting (`{1}`) challenge from the
saved state, the receiver's view tuple, and both parties' outputs. -/
structure MaskedOTRoundEnv where
  /-- First stage: decide a bit or emit a paused challenge and saved state word. -/
  choose : (n : ℕ) → (d : F.Desc) → ProbComp (Bool ⊕ MaskedOTChallengeChoice)
  /-- Second stage on a receiver-corrupting (`{1}`) challenge: guess a bit from the saved state,
  the receiver's view tuple, and both parties' outputs. -/
  guess : (n : ℕ) → (d : F.Desc) → List Bool →
    ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
        (maskedOTSchedule (F.Carrier d) (List Bool)) i) ×
      ((i : Fin 2) → OTOut (List Bool) i) → ProbComp Bool

variable {F} in
/-- The `Composition.RoundChallenge`-valued environment induced by a two-stage `MaskedOTRoundEnv`.
Non-receiver coalitions default to `pure false` (and are likewise rejected with `pure false` by
`F.roundEnvToKDFDistinguisher`). -/
@[expose] def MaskedOTRoundEnv.toRoundEnv (E : F.MaskedOTRoundEnv)
    (n : ℕ) (d : F.Desc) :
    ProbComp (Bool ⊕ RoundChallenge (spec₁ := otSpec (List Bool))
      (fun _ => maskedOTSchedule (F.Carrier d) (List Bool))
      (fun _ => MaskedOTCoins (F.Carrier d))) :=
  (Sum.map id fun ch =>
    { op := ()
      coalition := ch.coalition
      query := ch.query
      guess := fun r =>
        if h : ch.coalition = ({1} : Finset (Fin 2)) then
          E.guess n d ch.state (fun s => r.1 ⟨s.val, h.symm ▸ s.property⟩, r.2)
        else pure false }) <$> E.choose n d

variable {F} in
/-- A two-stage masked-OT round environment is uniform strict PPT when both its first stage and its
receiver-challenge guessing stage are computed by uniform strict PPT machines. -/
structure MaskedOTRoundEnv.IsPPT (E : F.MaskedOTRoundEnv) : Prop where
  /-- The first stage is uniform strict PPT on `(1ⁿ, d)`. -/
  choose : IsPPTOn (encProd encUnary F.encDesc) (encSum encBool encMaskedOTChallengeChoice)
    fun p => E.choose p.1 p.2
  /-- The receiver-challenge guessing stage is uniform strict PPT on
  `F.encMaskedOTReceiverGuessInput`. -/
  guess : IsPPTOn F.encMaskedOTReceiverGuessInput encBool
    fun y => E.guess y.secParam y.desc y.state (y.views, y.outputs)

/-- The receiver view words handed to the distinguisher by `maskedOTReceiverToKDFDistinguisher` and
`roundEnvToKDFDistinguisher`. -/
private def kdfMaskedOTReceiverViewWordsOf (H : F.Desc × List Bool → List Bool)
    (x : F.KDFInput) (m₀ m₁ : List Bool) (σ : Bool) : MaskedOTReceiverViewWords :=
  let d := x.groupParameters
  let uWord := F.encode d x.leftPublic
  let pad := H (d, uWord)
  let cChosen := Cslib.BitString.listXor pad.length [pad, if σ then m₁ else m₀]
  let cUnchosen := Cslib.BitString.listXor x.key.length [x.key, if σ then m₀ else m₁]
  ⟨σ, uWord, if σ then cUnchosen else cChosen, if σ then cChosen else cUnchosen⟩

/-- Flat field tuple matching `F.encMaskedOTReceiverGuessInputFields` produced by the KDF
reductions. -/
private def kdfMaskedOTReceiverGuessWords (H : F.Desc × List Bool → List Bool)
    (x : F.KDFInput) (state m₀ m₁ : List Bool) (σ : Bool) :
    ℕ × F.Desc × List Bool × List Bool × List Bool :=
  (x.secParam, x.groupParameters, state,
    encMaskedOTReceiverViewWords (F.kdfMaskedOTReceiverViewWordsOf H x m₀ m₁ σ),
    if σ then m₁ else m₀)

/-- `kdfMaskedOTReceiverGuessWords` is computable in polynomial time whenever `H` and its arguments
are. -/
@[local fun_prop]
private theorem kdfMaskedOTReceiverGuessWords_polyTime {γ : Type} {enc : γ ↪ List Bool}
    {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {x : γ → F.KDFInput} {state m₀ m₁ : γ → List Bool} {σ : γ → Bool}
    (hx : ComputableInPolyTime x enc F.encKDFInput)
    (hst : ComputableInPolyTime state enc encBits)
    (hm₀ : ComputableInPolyTime m₀ enc encBits)
    (hm₁ : ComputableInPolyTime m₁ enc encBits)
    (hσ : ComputableInPolyTime σ enc encBool) :
    ComputableInPolyTime
      (fun a => F.kdfMaskedOTReceiverGuessWords H (x a) (state a) (m₀ a) (m₁ a) (σ a))
      enc F.encMaskedOTReceiverGuessInputFields := by
  realize_ppt [kdfMaskedOTReceiverGuessWords, kdfMaskedOTReceiverViewWordsOf]

/-- `kdfMaskedOTReceiverGuessWords` agrees with the encoded fields of the view and output built by
`maskedOTPadTest`. -/
private theorem kdfMaskedOTReceiverGuessWords_eq (H : F.Desc × List Bool → List Bool)
    (x : F.KDFInput) (state : List Bool) (q : (i : Fin 2) → OTIn (List Bool) i) :
    let σ : Bool := q 1
    F.kdfMaskedOTReceiverGuessWords H x state (q 0).1 (q 0).2 σ =
      (x.secParam, x.groupParameters, state,
        F.encMaskedOTReceiverViews x.groupParameters
          (singletonView (maskedOTReceiverView σ x.leftPublic
            (maskedOTSimMsg σ
              (F.kdfMask H x.groupParameters x.leftPublic (otOutputs q 1))
              (Cslib.BitString.listXor x.key.length
                [x.key, if σ then (q 0).1 else (q 0).2])))),
        encMaskedOTOutWords (otOutputs q)) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
  · dsimp only [kdfMaskedOTReceiverViewWordsOf, encMaskedOTReceiverViews,
      maskedOTReceiverViewWords, maskedOTReceiverView, maskedOTSimMsg, singletonView, kdfMask]
    cases hσ : (q 1 : Bool) <;>
      (simp only [otOutputs, hσ, Bool.false_eq_true, ↓reduceIte]; rfl)
  · rfl

/-- **Uniform strict-PPT certificate for `maskedOTReceiverToKDFDistinguisher`.** Original efficiency
witness stepping toward #6045: when the key-derivation function `H`, the three components of the
input family `x`, and the corrupted-receiver distinguisher `D` (on
`F.encMaskedOTReceiverGuessInput`) are efficient, `F.maskedOTReceiverToKDFDistinguisher H x D` is
uniform strict PPT (`KDFDistinguisher.IsPPT`). -/
theorem isPPT_maskedOTReceiverToKDFDistinguisher {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → OTIn (List Bool) i}
    (hm₀ : ComputableInPolyTime (fun p : ℕ × F.Desc => (x p.1 p.2 0).1)
      (encProd encUnary F.encDesc) encBits)
    (hm₁ : ComputableInPolyTime (fun p : ℕ × F.Desc => (x p.1 p.2 0).2)
      (encProd encUnary F.encDesc) encBits)
    (hσ : ComputableInPolyTime (fun p : ℕ × F.Desc => (x p.1 p.2 1 : Bool))
      (encProd encUnary F.encDesc) encBool)
    {D : (n : ℕ) → (d : F.Desc) →
      ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)) i) ×
        ((i : Fin 2) → OTOut (List Bool) i) → ProbComp Bool}
    (hD : IsPPTOn F.encMaskedOTReceiverGuessInput encBool
      fun y => D y.secParam y.desc (y.views, y.outputs)) :
    (F.maskedOTReceiverToKDFDistinguisher H x D).IsPPT := by
  obtain ⟨W, hW, hWeq⟩ := hD.exists_bool_factor F.encMaskedOTReceiverGuessInput_apply
  have hprog : IsPPTOn F.encKDFInput encBool fun k =>
      W (F.kdfMaskedOTReceiverGuessWords H k []
        (x k.secParam k.groupParameters 0).1
        (x k.secParam k.groupParameters 0).2
        (x k.secParam k.groupParameters 1)) :=
    hW.preprocess (F.kdfMaskedOTReceiverGuessWords_polyTime hH .id' (.const [])
      (by realize_ppt) (by realize_ppt) (by realize_ppt))
  refine hprog.congr fun k => congrArg ProbComp.eval ?_
  exact (congrArg W
    (F.kdfMaskedOTReceiverGuessWords_eq H k [] (x k.secParam k.groupParameters))).trans
    (hWeq ⟨k.secParam, k.groupParameters, [], _, _⟩).symm

/-- Ideal-pad-sampling step toward #6045, not a plain-model `ProtocolFamily.SemiHonestSecure`
theorem: for deterministic group parameters `d : ℕ → F.Desc`, in the ideal pad-transfer hybrid
model `otWorld` with exact-uniform exponents (`F.kdfPads`), `F.SecureKDF` implies that every
efficient family of inputs `x` and uniform strict-PPT corrupted-receiver distinguisher `D` has
negligible semi-honest advantage when derived keys and receiver outputs have length `msgLen n`. -/
theorem SecureKDF.negligible_kdfMaskedOT_receiver_ideal
    {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    (hKDF : F.SecureKDF (fun n => PMF.pure (d n)) H msgLen)
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {x : (n : ℕ) → (d : F.Desc) → (i : Fin 2) → OTIn (List Bool) i}
    (hm₀ : ComputableInPolyTime (fun p : ℕ × F.Desc => (x p.1 p.2 0).1)
      (encProd encUnary F.encDesc) encBits)
    (hm₁ : ComputableInPolyTime (fun p : ℕ × F.Desc => (x p.1 p.2 0).2)
      (encProd encUnary F.encDesc) encBits)
    (hσ : ComputableInPolyTime (fun p : ℕ × F.Desc => (x p.1 p.2 1 : Bool))
      (encProd encUnary F.encDesc) encBool)
    {D : (n : ℕ) → (d : F.Desc) →
      ((i : ({1} : Finset (Fin 2))) → PartyView (OTIn (List Bool)) (MaskedOTCoins (F.Carrier d))
          (maskedOTSchedule (F.Carrier d) (List Bool)) i) ×
        ((i : Fin 2) → OTOut (List Bool) i) → ProbComp Bool}
    (hD : IsPPTOn F.encMaskedOTReceiverGuessInput encBool
      fun y => D y.secParam y.desc (y.views, y.outputs))
    (hH_len : ∀ n (r : F.Carrier (d n)), (H (d n, F.encode (d n) r)).length = msgLen n)
    (hout : ∀ n, (otOutputs (x n (d n)) 1 : List Bool).length = msgLen n) :
    Negligible fun n =>
      semiHonestAdvantage (maskedOT (F.kdfMask H (d n)) (F.kdfMask H (d n)) (F.kdfPads (d n)))
        (otWorld (F.Carrier (d n))) (otFunctionality (List Bool)) {1}
        (maskedOTReceiverSim (F.kdfMask H (d n)) (F.kdfPads (d n))
          (Cslib.BitString.sampleList (msgLen n))) (x n (d n)) (D n (d n)) := by
  have hkdf := hKDF _ (F.isPPT_maskedOTReceiverToKDFDistinguisher hH_pt hm₀ hm₁ hσ hD)
  refine hkdf.congr fun n => ?_
  rw [Game.advantage_comm]
  exact (F.semiHonestAdvantage_kdfMaskedOT_receiver_eq_kdf H msgLen x D n (d n)
    (hH_len n) (hout n)).symm

/-- **Uniform strict-PPT certificate for `roundEnvToKDFDistinguisher`.** Original efficiency witness
stepping toward #6045: when the key-derivation function `H` is polynomial time and
`E : F.MaskedOTRoundEnv` is uniform strict PPT (`E.IsPPT`),
`F.roundEnvToKDFDistinguisher H E.toRoundEnv` is uniform strict PPT (`KDFDistinguisher.IsPPT`). -/
theorem isPPT_roundEnvToKDFDistinguisher {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {E : F.MaskedOTRoundEnv} (hE : E.IsPPT) :
    (F.roundEnvToKDFDistinguisher H E.toRoundEnv).IsPPT := by
  obtain ⟨W, hW, hWeq⟩ := hE.guess.exists_bool_factor F.encMaskedOTReceiverGuessInput_apply
  have hprog : IsPPTOn F.encKDFInput encBool (fun k => do
      let r ← E.choose k.secParam k.groupParameters
      Sum.elim pure (fun ch =>
        if (if ch.corruptSender then false else ch.corruptReceiver) then
          W (F.kdfMaskedOTReceiverGuessWords H k ch.state ch.message₀ ch.message₁ ch.choiceBit)
        else pure false) r) := by
    realize_ppt
  refine hprog.congr fun k => ?_
  simp only [roundEnvToKDFDistinguisher, MaskedOTRoundEnv.toRoundEnv, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  cases r with
  | inl _ => rfl
  | inr ch =>
    by_cases hc : ch.coalition = ({1} : Finset (Fin 2))
    · obtain ⟨hcs, hcr⟩ := ch.coalition_eq_receiver_iff.mp hc
      simp only [Sum.elim_inr, Sum.map_inr, hcs, hcr, Bool.false_eq_true, ↓reduceIte, hc,
        ↓reduceDIte]
      exact congrArg ProbComp.eval
        ((congrArg W (F.kdfMaskedOTReceiverGuessWords_eq H k ch.state ch.query)).trans
          (hWeq ⟨k.secParam, k.groupParameters, ch.state, _, _⟩).symm)
    · have hflag : (if ch.corruptSender then false else ch.corruptReceiver) = false :=
        Bool.eq_false_iff.mpr fun h => hc (ch.coalition_eq_receiver_iff.mpr (by
          cases hcs : ch.corruptSender <;> simp_all))
      simp only [Sum.elim_inr, Sum.map_inr, hflag, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte]

/-- Ideal-pad-sampling step toward #6045, not a plain-model `ProtocolFamily.SemiHonestSecure`
theorem: under any setup law `setup`, in the ideal pad-transfer hybrid model `otWorld` with
exact-uniform exponents (`F.kdfPads`), `F.SecureKDF` implies that every uniform strict-PPT
two-stage round environment `E : F.MaskedOTRoundEnv` whose supported challenges corrupt the
receiver `{1}` with receiver outputs of length `msgLen n` has negligible round-game advantage.
Both length and support hypotheses are scoped to `(setup n).support`, so `msgLen n` may grow with
`n`. -/
theorem SecureKDF.negligible_roundGame_kdfMaskedOT_ideal
    {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {H : F.Desc × List Bool → List Bool} {msgLen : ℕ → ℕ}
    (hKDF : F.SecureKDF setup H msgLen)
    (hH_pt : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    (Sm : (n : ℕ) → (d : F.Desc) → (J : Finset (Fin 2)) → CoalitionSimulator
      (maskedOTSchedule (F.Carrier d) (List Bool)) (OTIn (List Bool))
      (MaskedOTCoins (F.Carrier d)) (OTOut (List Bool)) J)
    (hSm : ∀ n d, Sm n d {1} = maskedOTReceiverSim (F.kdfMask H d) (F.kdfPads d)
      (Cslib.BitString.sampleList (msgLen n)))
    {E : F.MaskedOTRoundEnv} (hE_ppt : E.IsPPT)
    (hH_len : ∀ n, ∀ d ∈ (setup n).support, ∀ r : F.Carrier d,
      (H (d, F.encode d r)).length = msgLen n)
    (hE_supp : ∀ n, ∀ d ∈ (setup n).support, ∀ ch,
      Sum.inr ch ∈ (ProbComp.eval (E.choose n d)).support →
        ch.coalition = ({1} : Finset (Fin 2)) ∧
          (if ch.choiceBit then ch.message₁ else ch.message₀).length = msgLen n) :
    Negligible fun n =>
      Game.advantage
        ((setup n).bind fun d => (ProbComp.eval (E.toRoundEnv n d)).bind
          (roundGame fun op J q =>
            ProbComp.eval (idealJoint (otWorld (List Bool) op) J (Sm n d J) q)))
        ((setup n).bind fun d => (ProbComp.eval (E.toRoundEnv n d)).bind
          (roundGame fun _ J q =>
            (maskedOT (F.kdfMask H d) (F.kdfMask H d) (F.kdfPads d)).realJoint
              (otWorld (F.Carrier d)) J q)) := by
  have hkdf := hKDF _ (F.isPPT_roundEnvToKDFDistinguisher hH_pt hE_ppt)
  refine hkdf.congr fun n => ?_
  rw [Game.advantage_comm]
  refine (F.advantage_bind_roundGame_kdfMaskedOT_eq_kdf setup H msgLen n (Sm n) (hSm n)
    E.toRoundEnv (hH_len n) fun d hd c hc => ?_).symm
  rw [MaskedOTRoundEnv.toRoundEnv, ProbComp.eval_map, PMF.support_map] at hc
  rcases hc with ⟨_ | ch, hch, ⟨⟩⟩
  exact hE_supp n d hd ch hch

end Cslib.Crypto.PrimeOrderGroupFamily
