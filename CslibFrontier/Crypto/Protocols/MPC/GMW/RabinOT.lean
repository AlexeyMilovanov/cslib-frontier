/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Negligible
public import CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge
public import CslibFrontier.Crypto.Protocols.MPC.RabinOT.ToOT

import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Negligible.Exp
import CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete

/-!
# Fixed-Circuit Statistical Semi-Honest GMW over Rabin OT

Fixed-circuit information-theoretic / statistical composition step toward #1212 (and #5293 for
efficiency certification): composes the $\mathrm{OT}_1^2$-hybrid Goldreich–Micali–Wigderson (GMW)
Boolean-circuit protocols (`gmwOT12Protocol` and `gmwOT12RandomizedProtocol`,
`CslibFrontier.Crypto.Protocols.MPC.GMW.OTBridge`) with Crépeau's statistically private realization
`crepeauOTProtocol k` of 1-out-of-2 bit oblivious transfer from `3 * k` Rabin oblivious transfers
(`CslibFrontier.Crypto.Protocols.MPC.RabinOT.ToOT`) via the uniform-cost composition bound
`semiHonestAdvantage_compose_le_add_mul`
(`CslibFrontier.Crypto.Protocols.MPC.Composition.Concrete`),
using unrestricted `ProbComp` simulators with **no `IsPPTOn` efficiency claim** and **no uniform
polynomial-time circuit-family compilation** (not computational PPT completeness).

For a fixed Boolean circuit `C`, the resulting `m`-party protocol in `rabinOTWorld` has concrete
joint view-and-output statistical semi-honest advantage at most
`(gmwOT12Schedule m n out C).oracleRounds * (2 * Real.exp (-(k : ℝ) / 6))` against every
computationally unbounded `ProbComp` distinguisher (for all static coalitions `I` on deterministic
circuits, and all proper static coalitions `I ≠ Finset.univ` on randomized circuits), hence
negligible in `k` for a fixed circuit.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.gmwRabinOTSchedule`: schedule of GMW composed with
  `crepeauOTSchedule k`.
* `Cslib.Crypto.Protocols.MPC.gmwRabinOTProtocol`, `Cslib.Crypto.Protocols.MPC.gmwRabinOTSim`:
  deterministic `m`-party GMW protocol and unrestricted `ProbComp` coalition simulator in
  `rabinOTWorld`.
* `Cslib.Crypto.Protocols.MPC.gmwRabinOTRandomizedProtocol`,
  `Cslib.Crypto.Protocols.MPC.gmwRabinOTRandomizedSim`: randomized `m`-party GMW protocol and
  unrestricted `ProbComp` coalition simulator in `rabinOTWorld`.

## Main results

* `Cslib.Crypto.Protocols.MPC.oracleRounds_gmwRabinOTSchedule`: exact Rabin-OT call count
  `3 * k * (gmwOT12Schedule m n out C).oracleRounds`.
* `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_gmwRabinOT_le`,
  `Cslib.Crypto.Protocols.MPC.semiHonestAdvantage_gmwRabinOTRandomized_le`: fixed-circuit concrete
  statistical semi-honest advantage bounds for GMW over `crepeauOTProtocol k` for every `k : ℕ`
  (unrestricted `ProbComp` simulators, no `IsPPTOn` claim; #1212, #5293).
* `Cslib.Crypto.Protocols.MPC.negligible_semiHonestAdvantage_gmwRabinOT`,
  `Cslib.Crypto.Protocols.MPC.negligible_semiHonestAdvantage_gmwRabinOTRandomized`: fixed-circuit
  negligibility in `k` uniformly over arbitrary input and unbounded distinguisher families
  (unrestricted `ProbComp` simulators, no `IsPPTOn` claim; #1212, #5293).

## Scope and modeling boundaries

The security bounds are fixed-circuit information-theoretic steps: they quantify over all
computationally unbounded `ProbComp` distinguishers and construct unrestricted `ProbComp`
simulators with no `IsPPTOn` / `IsOraclePPTOn` efficiency claim and no uniform polynomial-time
circuit-family compilation (tracked under #1212 and #5293). For deterministic circuits the bound
holds against all static coalitions `I`; for randomized circuits it holds against all proper static
coalitions `I ≠ Finset.univ`, inheriting the coalition quantifier from
`perfectSemiHonestPrivateProper_gmwOT12Randomized`.

## References

Motivating background references for the underlying $\mathrm{OT}_1^4$-hybrid GMW construction and
Crépeau's Rabin-OT-to-$\mathrm{OT}_1^2$ reduction (this module is an unregistered fixed-circuit
statistical composition step and does not claim computational PPT Goldreich Theorem 7.5.7 /
Theorem 7.5.12 or primary-source-checked theorem locators from either work):

* [C. Crépeau, *Equivalence Between Two Flavours of Oblivious Transfers*][Crepeau1988], CRYPTO '87,
  LNCS 293, Springer, 1988, pp. 350–354.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Cambridge University Press, 2004.
-/

public section

namespace Cslib.Crypto.Protocols.MPC

open Cslib Cslib.Crypto Cslib.Probability Cslib.Circuits
open scoped NNReal

/-! ### GMW over Any Statistically Private Bit Oblivious Transfer -/

/-- **Deterministic GMW over any statistically private 1-out-of-2 bit OT.** Replacing every
`otSpec Bool` call of `gmwOT12Protocol` by a two-party protocol `Sub` in `W₂` whose semi-honest
advantage against ideal bit OT is at most `ε` for every sub-coalition, input pair, and
distinguisher yields semi-honest advantage at most `(gmwOT12Schedule m n out C).oracleRounds * ε`
against every static coalition `I`. -/
private theorem semiHonestAdvantage_gmwOT12_compose_le (m n out : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out)) {spec₂ : MultiOracleSpec}
    {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type} (W₂ : MultiOracleWorld spec₂)
    (Sub : Protocol 2 spec₂ sc₂ ((otSpec Bool).Query ()) Coins₂ ((otSpec Bool).Answer ()))
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((otSpec Bool).Query ()) Coins₂ ((otSpec Bool).Answer ()) J)
    (ε : ℝ≥0) (hε : ∀ J q D', semiHonestAdvantage Sub W₂ (otWorld Bool ()) J (S₂ J) q D' ≤ ε)
    (I : Finset (Fin m)) (x : (i : Fin m) → BitString n)
    (D : ((i : I) → PartyView (fun _ => BitString n)
      (Schedule.ComposedCoins (fun _ => Coins₂) _ (gmwOT12Schedule m n out C))
      (Schedule.compose (fun _ => sc₂) (gmwOT12Schedule m n out C)) i) ×
      ((i : Fin m) → BitString out) → ProbComp Bool) :
    semiHonestAdvantage ((gmwOT12Protocol m n out C).compose fun _ => Sub) W₂
        (Functionality.ofDeterministic (circuitFunctionality m n out C)) I
        (composeSim (gmwOT12Protocol m n out C) (gmwOT12Sim m n out C I) fun _ => S₂) x D ≤
      ((gmwOT12Schedule m n out C).oracleRounds : ℝ≥0) * ε := by
  have h := semiHonestAdvantage_compose_le_add_mul (gmwOT12Protocol m n out C) (otWorld Bool) W₂
    (Functionality.ofDeterministic (circuitFunctionality m n out C)) I (gmwOT12Sim m n out C I)
    (fun _ => Sub) (fun _ => S₂) ε (fun _ => hε) x D
  rwa [(perfectSemiHonestPrivate_gmwOT12 m n out C).semiHonestAdvantage_eq_zero, zero_add] at h

/-- **Randomized GMW over any statistically private 1-out-of-2 bit OT.** As
`semiHonestAdvantage_gmwOT12_compose_le` for randomized Boolean circuits and every proper static
coalition `I ≠ Finset.univ`. -/
private theorem semiHonestAdvantage_gmwOT12Randomized_compose_le (m coins n out : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * out)) {spec₂ : MultiOracleSpec}
    {sc₂ : Schedule 2 spec₂} {Coins₂ : Fin 2 → Type} (W₂ : MultiOracleWorld spec₂)
    (Sub : Protocol 2 spec₂ sc₂ ((otSpec Bool).Query ()) Coins₂ ((otSpec Bool).Answer ()))
    (S₂ : (J : Finset (Fin 2)) →
      CoalitionSimulator sc₂ ((otSpec Bool).Query ()) Coins₂ ((otSpec Bool).Answer ()) J)
    (ε : ℝ≥0) (hε : ∀ J q D', semiHonestAdvantage Sub W₂ (otWorld Bool ()) J (S₂ J) q D' ≤ ε)
    (I : Finset (Fin m)) (hI : I ≠ Finset.univ) (x : (i : Fin m) → BitString n)
    (D : ((i : I) → PartyView (fun _ => BitString n)
      (Schedule.ComposedCoins (fun _ => Coins₂) _ (gmwOT12Schedule m (n + coins) out
        (C.comp (xorPreludeCircuit m n coins))))
      (Schedule.compose (fun _ => sc₂) (gmwOT12Schedule m (n + coins) out
        (C.comp (xorPreludeCircuit m n coins)))) i) ×
      ((i : Fin m) → BitString out) → ProbComp Bool) :
    semiHonestAdvantage ((gmwOT12RandomizedProtocol m coins n out C).compose fun _ => Sub) W₂
        (randomizedCircuitFunctionality m coins n out C) I
        (composeSim (gmwOT12RandomizedProtocol m coins n out C)
          (gmwOT12RandomizedSim m coins n out C I) fun _ => S₂) x D ≤
      ((gmwOT12Schedule m (n + coins) out
        (C.comp (xorPreludeCircuit m n coins))).oracleRounds : ℝ≥0) * ε := by
  have h := semiHonestAdvantage_compose_le_add_mul (gmwOT12RandomizedProtocol m coins n out C)
    (otWorld Bool) W₂ (randomizedCircuitFunctionality m coins n out C) I
    (gmwOT12RandomizedSim m coins n out C I) (fun _ => Sub) (fun _ => S₂) ε (fun _ => hε) x D
  have h0 : semiHonestAdvantage (gmwOT12RandomizedProtocol m coins n out C) (otWorld Bool)
      (randomizedCircuitFunctionality m coins n out C) I (gmwOT12RandomizedSim m coins n out C I)
      x (composeDistinguisher (gmwOT12RandomizedProtocol m coins n out C) (fun _ => S₂) I x D) =
      0 := by
    rw [semiHonestAdvantage, ProbComp.eval_bind,
      perfectSemiHonestPrivateProper_gmwOT12Randomized m coins n out C I hI x, Game.advantage_self]
  rwa [h0, zero_add] at h

/-! ### GMW over Crépeau's Rabin-OT Construction -/

/-- Schedule of `gmwOT12Protocol` with every `otSpec Bool` call expanded into Crépeau's `3 * k`
Rabin-OT schedule. -/
@[expose, reducible] def gmwRabinOTSchedule (m n out k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * out)) : Schedule m rabinOTSpec :=
  Schedule.compose (fun _ => crepeauOTSchedule k) (gmwOT12Schedule m n out C)

/-- **Deterministic GMW in the Rabin-OT-hybrid model**: `gmwOT12Protocol` with every `otSpec Bool`
call replaced by Crépeau's `3 * k`-call Rabin-OT protocol `crepeauOTProtocol k`. -/
@[expose] noncomputable def gmwRabinOTProtocol (m n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out)) :=
  (gmwOT12Protocol m n out C).compose fun _ => crepeauOTProtocol k

/-- Composed coalition simulator for `gmwRabinOTProtocol m n out k C`. -/
@[expose] noncomputable def gmwRabinOTSim (m n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out)) (I : Finset (Fin m)) :=
  composeSim (gmwOT12Protocol m n out C) (gmwOT12Sim m n out C I) fun _ => crepeauOTSim k

/-- **Randomized GMW in the Rabin-OT-hybrid model**: `gmwOT12RandomizedProtocol` with every
`otSpec Bool` call replaced by `crepeauOTProtocol k`. -/
@[expose] noncomputable def gmwRabinOTRandomizedProtocol (m coins n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * out)) :=
  (gmwOT12RandomizedProtocol m coins n out C).compose fun _ => crepeauOTProtocol k

/-- Composed coalition simulator for `gmwRabinOTRandomizedProtocol m coins n out k C`. -/
@[expose] noncomputable def gmwRabinOTRandomizedSim (m coins n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * out)) (I : Finset (Fin m)) :=
  composeSim (gmwOT12RandomizedProtocol m coins n out C)
    (gmwOT12RandomizedSim m coins n out C I) fun _ => crepeauOTSim k

/-- `gmwRabinOTSchedule` makes `3 * k` Rabin-OT calls per `otSpec Bool` call of `gmwOT12Schedule`.
-/
@[simp] theorem oracleRounds_gmwRabinOTSchedule (m n out k : ℕ)
    (C : Circuit Boolean.signature (m * n) (m * out)) :
    (gmwRabinOTSchedule m n out k C).oracleRounds =
      3 * k * (gmwOT12Schedule m n out C).oracleRounds :=
  Schedule.oracleRounds_compose_const _ _ _ fun _ => oracleRounds_crepeauOTSchedule k

private theorem semiHonestAdvantage_crepeauOT_le_toNNReal (k : ℕ) (J : Finset (Fin 2))
    (q : (s : Fin 2) → (otSpec Bool).Query () s)
    (D' : ((i : J) → PartyView ((otSpec Bool).Query ()) (CrepeauCoins k)
      (crepeauOTSchedule k) i) × ((i : Fin 2) → (otSpec Bool).Answer () i) → ProbComp Bool) :
    semiHonestAdvantage (crepeauOTProtocol k) rabinOTWorld (otWorld Bool ()) J (crepeauOTSim k J)
      q D' ≤ Real.toNNReal (2 * Real.exp (-(k : ℝ) / 6)) :=
  (NNReal.coe_le_coe.mp <| (semiHonestAdvantage_crepeauOT_le k J q D').trans_eq
    (Real.coe_toNNReal _ (by positivity)).symm)

/-- Fixed-circuit concrete statistical semi-honest advantage bound (unrestricted `ProbComp`
simulator `gmwRabinOTSim`, no `IsPPTOn` efficiency claim; step toward #1212 and #5293, not
computational PPT completeness): for every `k : ℕ`, deterministic Boolean circuit `C`, static
coalition `I`, input tuple `x`, and computationally unbounded distinguisher `D`, the semi-honest
advantage against `gmwRabinOTProtocol m n out k C` in `rabinOTWorld` is at most
`(gmwOT12Schedule m n out C).oracleRounds * (2 * Real.exp (-k / 6))`. At `k = 0` with
`oracleRounds > 0` the bound is `≥ 2` and holds trivially (matching
`semiHonestAdvantage_crepeauOT_le`).
-/
theorem semiHonestAdvantage_gmwRabinOT_le (m n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out)) (I : Finset (Fin m))
    (x : (i : Fin m) → BitString n)
    (D : ((i : I) → PartyView (fun _ => BitString n)
      (Schedule.ComposedCoins (fun _ => CrepeauCoins k) _ (gmwOT12Schedule m n out C))
      (gmwRabinOTSchedule m n out k C) i) × ((i : Fin m) → BitString out) → ProbComp Bool) :
    (semiHonestAdvantage (gmwRabinOTProtocol m n out k C) rabinOTWorld
        (Functionality.ofDeterministic (circuitFunctionality m n out C)) I
        (gmwRabinOTSim m n out k C I) x D : ℝ) ≤
      ((gmwOT12Schedule m n out C).oracleRounds : ℝ) * (2 * Real.exp (-(k : ℝ) / 6)) := by
  have h := semiHonestAdvantage_gmwOT12_compose_le m n out C rabinOTWorld (crepeauOTProtocol k)
    (crepeauOTSim k) (Real.toNNReal (2 * Real.exp (-(k : ℝ) / 6)))
    (semiHonestAdvantage_crepeauOT_le_toNNReal k) I x D
  simpa [gmwRabinOTProtocol, gmwRabinOTSim, Real.coe_toNNReal _ (by positivity :
    0 ≤ 2 * Real.exp (-(k : ℝ) / 6))] using NNReal.coe_le_coe.mpr h

/-- Fixed-circuit concrete statistical semi-honest advantage bound for randomized Boolean circuits
and every proper static coalition `I ≠ Finset.univ` (unrestricted `ProbComp` simulator
`gmwRabinOTRandomizedSim`, no `IsPPTOn` efficiency claim; step toward #1212 and #5293, not
computational PPT completeness). At `k = 0` with `oracleRounds > 0` the bound is `≥ 2` and holds
trivially. -/
theorem semiHonestAdvantage_gmwRabinOTRandomized_le (m coins n out k : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * out)) (I : Finset (Fin m))
    (hI : I ≠ Finset.univ) (x : (i : Fin m) → BitString n)
    (D : ((i : I) → PartyView (fun _ => BitString n)
      (Schedule.ComposedCoins (fun _ => CrepeauCoins k) _
        (gmwOT12Schedule m (n + coins) out (C.comp (xorPreludeCircuit m n coins))))
      (gmwRabinOTSchedule m (n + coins) out k (C.comp (xorPreludeCircuit m n coins))) i) ×
      ((i : Fin m) → BitString out) → ProbComp Bool) :
    (semiHonestAdvantage (gmwRabinOTRandomizedProtocol m coins n out k C) rabinOTWorld
        (randomizedCircuitFunctionality m coins n out C) I
        (gmwRabinOTRandomizedSim m coins n out k C I) x D : ℝ) ≤
      ((gmwOT12Schedule m (n + coins) out
        (C.comp (xorPreludeCircuit m n coins))).oracleRounds : ℝ) *
        (2 * Real.exp (-(k : ℝ) / 6)) := by
  have h := semiHonestAdvantage_gmwOT12Randomized_compose_le m coins n out C rabinOTWorld
    (crepeauOTProtocol k) (crepeauOTSim k) (Real.toNNReal (2 * Real.exp (-(k : ℝ) / 6)))
    (semiHonestAdvantage_crepeauOT_le_toNNReal k) I hI x D
  simpa [gmwRabinOTRandomizedProtocol, gmwRabinOTRandomizedSim,
    Real.coe_toNNReal _ (by positivity : 0 ≤ 2 * Real.exp (-(k : ℝ) / 6))] using
    NNReal.coe_le_coe.mpr h

/-- Fixed-circuit statistical negligibility step for deterministic GMW over `crepeauOTProtocol k`
(unrestricted `ProbComp` simulator `gmwRabinOTSim`, no `IsPPTOn` efficiency claim; tracked under
#1212 and #5293, not computational PPT completeness): for a fixed circuit `C` and coalition `I`,
and arbitrary input tuples `x k` and unbounded distinguishers `D k`, the semi-honest advantage is
negligible in `k`. -/
theorem negligible_semiHonestAdvantage_gmwRabinOT (m n out : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n) (m * out)) (I : Finset (Fin m))
    (x : ℕ → (i : Fin m) → BitString n)
    (D : (k : ℕ) → ((i : I) → PartyView (fun _ => BitString n)
      (Schedule.ComposedCoins (fun _ => CrepeauCoins k) _ (gmwOT12Schedule m n out C))
      (gmwRabinOTSchedule m n out k C) i) × ((i : Fin m) → BitString out) → ProbComp Bool) :
    Negligible fun k => semiHonestAdvantage (gmwRabinOTProtocol m n out k C) rabinOTWorld
      (Functionality.ofDeterministic (circuitFunctionality m n out C)) I
      (gmwRabinOTSim m n out k C I) (x k) (D k) :=
  negligible_of_coe_le (negligible_toNNReal_mul_exp_neg_div _ (a := 6) (by norm_num)) fun k => by
    rw [mul_assoc]
    exact semiHonestAdvantage_gmwRabinOT_le m n out k C I (x k) (D k)

/-- Fixed-circuit statistical negligibility step for randomized GMW over `crepeauOTProtocol k`
(unrestricted `ProbComp` simulator `gmwRabinOTRandomizedSim`, no `IsPPTOn` efficiency claim;
tracked under #1212 and #5293, not computational PPT completeness): for a fixed randomized circuit
`C` and proper static coalition `I ≠ Finset.univ`, and arbitrary input tuples `x k` and unbounded
distinguishers `D k`, the semi-honest advantage is negligible in `k`. -/
theorem negligible_semiHonestAdvantage_gmwRabinOTRandomized (m coins n out : ℕ) [NeZero m]
    (C : Circuit Boolean.signature (m * n + coins) (m * out)) (I : Finset (Fin m))
    (hI : I ≠ Finset.univ) (x : ℕ → (i : Fin m) → BitString n)
    (D : (k : ℕ) → ((i : I) → PartyView (fun _ => BitString n)
      (Schedule.ComposedCoins (fun _ => CrepeauCoins k) _
        (gmwOT12Schedule m (n + coins) out (C.comp (xorPreludeCircuit m n coins))))
      (gmwRabinOTSchedule m (n + coins) out k (C.comp (xorPreludeCircuit m n coins))) i) ×
      ((i : Fin m) → BitString out) → ProbComp Bool) :
    Negligible fun k => semiHonestAdvantage (gmwRabinOTRandomizedProtocol m coins n out k C)
      rabinOTWorld (randomizedCircuitFunctionality m coins n out C) I
      (gmwRabinOTRandomizedSim m coins n out k C I) (x k) (D k) :=
  negligible_of_coe_le (negligible_toNNReal_mul_exp_neg_div _ (a := 6) (by norm_num)) fun k => by
    rw [mul_assoc]
    exact semiHonestAdvantage_gmwRabinOTRandomized_le m coins n out k C I hI (x k) (D k)

end Cslib.Crypto.Protocols.MPC
