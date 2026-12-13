/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.HonestSender
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer

/-!
# Concrete Ideal-Sampling DDH Transfer Helpers for CRS-Hybrid 1-out-of-2 OT

Packages the ideal-sampling concrete bounds of
`CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer` (`pvwOTProtocolIdeal F d` vs
`(fot Bool).toProtocol` with straight-line simulator `pvwOTSimIdeal F d` and general composed
simulator `compSim (pvwOTSimIdeal F d) A`) into `Game.IndistinguishableWithin` statements across
all four static corruption sets (`C = {0}`, `{0, 1}`, `{1}`, and `∅`).

## Scope and model gap

As documented in `CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Protocol`,
`pvwOTProtocolIdeal`, `pvwOTSimIdeal`, and `pvwDDHDistinguisher` sample exponents via the
`noncomputable` finite-uniform primitive `pvwUnifExp` (`ProbComp.unifFin`). Because
`pvwDDHDistinguisher` is not realized by a fair-coin `MultiTapePTM`, the honest-sender (`0 ∉ C`)
theorems below are **conditional algebraic transfer steps (not concrete security theorems)** that
take a caller-supplied hypothesis `hWithin` placing `pvwDDHDistinguisher` in `WithinDDH`. The
unresolved real-sampling and reduction-efficiency certificates are tracked in #5293 and #8377.
Corrupted-sender cases (`(0 : Fin 2) ∈ C`) hold unconditionally for `pvwOTProtocolIdeal` with exact
`0` error and no DDH assumption.

## Main results

* `Cslib.Crypto.Protocols.UC.pvwOTIdeal_corruptSender_indistinguishableWithin`: exact `0`-error
  concrete bound for `pvwOTProtocolIdeal` whenever `(0 : Fin 2) ∈ C` (`C = {0}` and `{0, 1}`).
* `Cslib.Crypto.Protocols.UC.pvwOTIdeal_indistinguishableWithin_of_reduction_within`: conditional
  algebraic transfer step for `pvwOTProtocolIdeal` and any `ExecAdversary A` with
  `compSim (pvwOTSimIdeal F d) A`, assuming `WithinDDH` on `pvwDDHDistinguisher`.
* `Cslib.Crypto.Protocols.UC.pvwOTIdeal_dummy_indistinguishableWithin_of_reduction_within`:
  conditional algebraic transfer step for `pvwOTProtocolIdeal` against `dummyAdversary` and
  `pvwOTSimIdeal F d`, assuming `WithinDDH` on `pvwDDHDistinguisher`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

private theorem advantage_pvwOT_le_ideal (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (Z : Environment 2 (OTInput Bool) (OTOutput Bool) Q R)
    (draw : Computational.Sampler) (κ : ℕ) :
    Game.advantage
      (Computational.sampled (exec (pvwOTProtocolIdeal F d) A C Z) draw κ)
      (Computational.sampled
        (exec (fot Bool).toProtocol (compSim (pvwOTSimIdeal F d) A) C Z) draw κ) ≤
      if (0 : Fin 2) ∈ C then 0
      else
        Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F C (absorbAdversary C A Z) draw) κ)
          (F.toPrimeOrderGroupFamily.ddhRandomGame (fun n => PMF.pure (d n))
            (pvwDDHDistinguisher F C (absorbAdversary C A Z) draw) κ) +
        (F.order (d κ) : ℝ≥0)⁻¹ := by
  have hreal : Computational.sampled (exec (pvwOTProtocolIdeal F d) A C Z) draw κ =
      (draw κ).eval.bind fun z =>
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C (absorbAdversary C A Z) κ z).eval :=
    congrArg (fun f => (draw κ).eval.bind f)
      (funext fun z => congrArg ProbComp.eval (exec_eq_exec_dummy _ A C Z κ z))
  have hideal : Computational.sampled
      (exec (fot Bool).toProtocol (compSim (pvwOTSimIdeal F d) A) C Z) draw κ =
      (draw κ).eval.bind fun z =>
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C (absorbAdversary C A Z) κ z).eval :=
    congrArg (fun f => (draw κ).eval.bind f)
      (funext fun z => congrArg ProbComp.eval (exec_compSim _ (pvwOTSimIdeal F d) A C Z κ z))
  rw [hreal, hideal]
  exact advantage_pvwOT_dummy_sampled_le_ideal F d C (absorbAdversary C A Z) draw κ

/-- Original library theorem (ideal-sampling protocol, #8377 / #5293) for corrupted sender
(`0 ∈ C`, i.e., `C = {0}` or `C = {0, 1}`): exact `0`-error concrete `Game.IndistinguishableWithin`
bound for `pvwOTProtocolIdeal F d` against `(fot Bool).toProtocol` with simulator
`compSim (pvwOTSimIdeal F d) A`, requiring no DDH assumption and holding for arbitrary
`(Resource, Within)`. -/
theorem pvwOTIdeal_corruptSender_indistinguishableWithin (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (draw : Computational.Sampler) {Resource : Type*}
    (Within : ℕ → Resource → Environment 2 (OTInput Bool) (OTOutput Bool) Q R → Prop) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (pvwOTProtocolIdeal F d) A C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fot Bool).toProtocol (compSim (pvwOTSimIdeal F d) A) C Z) draw κ)
      Within (fun _ _ => 0) := by
  intro κ _ Z _
  have hle := advantage_pvwOT_le_ideal F d C A Z draw κ
  simpa [h0] using hle

/-- Conditional algebraic transfer step (not a concrete security theorem; see #5293 and #8377) for
the ideal-sampling protocol `pvwOTProtocolIdeal F d` and an arbitrary adversary `A`: packages the
four-corruption advantage bound into `Game.IndistinguishableWithin` using the caller-supplied
`hWithin` hypothesis placing the constructed `noncomputable` reduction
`pvwDDHDistinguisher F C (absorbAdversary C A Z) draw` in `WithinDDH`. -/
theorem pvwOTIdeal_indistinguishableWithin_of_reduction_within
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (C : Finset (Fin 2)) {Q R : Type}
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR Q R)
    (draw : Computational.Sampler)
    {Res : Type*} {WithinDDH : ℕ → Res → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → Res → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => PMF.pure (d n))
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => PMF.pure (d n))
      WithinDDH εDDH)
    {UCRes : Type*} (WithinUC : ℕ → UCRes → Environment 2 (OTInput Bool) (OTOutput Bool) Q R → Prop)
    (mapRes : ℕ → UCRes → Res)
    (hWithin : (0 : Fin 2) ∉ C → ∀ κ r Z, WithinUC κ r Z →
      WithinDDH κ (mapRes κ r) (pvwDDHDistinguisher F C (absorbAdversary C A Z) draw)) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled (exec (pvwOTProtocolIdeal F d) A C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fot Bool).toProtocol (compSim (pvwOTSimIdeal F d) A) C Z) draw κ)
      WithinUC
      (fun κ r =>
        if (0 : Fin 2) ∈ C then 0 else εDDH κ (mapRes κ r) + (F.order (d κ) : ℝ≥0)⁻¹) := by
  intro κ r Z hw
  by_cases h0 : (0 : Fin 2) ∈ C
  · simpa [h0] using
      pvwOTIdeal_corruptSender_indistinguishableWithin F d h0 A draw WithinUC κ r Z hw
  · simp only [h0, ↓reduceIte]
    refine (advantage_pvwOT_le_ideal F d C A Z draw κ).trans ?_
    simp only [h0, ↓reduceIte]
    exact add_le_add
      (hDDH κ (mapRes κ r) (pvwDDHDistinguisher F C (absorbAdversary C A Z) draw)
        (hWithin h0 κ r Z hw))
      le_rfl

/-- Conditional algebraic transfer step (not a concrete security theorem; see #5293 and #8377) for
the ideal-sampling protocol `pvwOTProtocolIdeal F d` against `dummyAdversary` and
`pvwOTSimIdeal F d`: delegates to `pvwOTIdeal_indistinguishableWithin_of_reduction_within` at
`dummyAdversary` (simplifying `compSim (pvwOTSimIdeal F d) (dummyAdversary 2 _ _)` via
`exec_compSim` and `absorbAdversary_dummy`) and packages the advantage bound into
`Game.IndistinguishableWithin` using the caller-supplied `hWithin` hypothesis on
`pvwDDHDistinguisher F C Z draw`. -/
theorem pvwOTIdeal_dummy_indistinguishableWithin_of_reduction_within
    (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (C : Finset (Fin 2)) (draw : Computational.Sampler)
    {Res : Type*} {WithinDDH : ℕ → Res → F.toPrimeOrderGroupFamily.DDHDistinguisher → Prop}
    {εDDH : ℕ → Res → ℝ≥0}
    (hDDH : Game.IndistinguishableWithin
      (F.toPrimeOrderGroupFamily.ddhRealGame fun n => PMF.pure (d n))
      (F.toPrimeOrderGroupFamily.ddhRandomGame fun n => PMF.pure (d n))
      WithinDDH εDDH)
    {UCRes : Type*} (WithinUC : ℕ → UCRes → PVWEnvironment → Prop)
    (mapRes : ℕ → UCRes → Res)
    (hWithin : (0 : Fin 2) ∉ C → ∀ κ r Z, WithinUC κ r Z →
      WithinDDH κ (mapRes κ r) (pvwDDHDistinguisher F C Z draw)) :
    Game.IndistinguishableWithin
      (fun Z κ => Computational.sampled
        (exec (pvwOTProtocolIdeal F d) (dummyAdversary 2 _ _) C Z) draw κ)
      (fun Z κ => Computational.sampled
        (exec (fot Bool).toProtocol (pvwOTSimIdeal F d) C Z) draw κ)
      WithinUC
      (fun κ r =>
        if (0 : Fin 2) ∈ C then 0 else εDDH κ (mapRes κ r) + (F.order (d κ) : ℝ≥0)⁻¹) := by
  have h := pvwOTIdeal_indistinguishableWithin_of_reduction_within F d C (dummyAdversary 2 _ _) draw
    hDDH WithinUC mapRes
    (fun h0 κ r Z hw => by simpa only [absorbAdversary_dummy] using hWithin h0 κ r Z hw)
  intro κ r Z hw
  simpa only [Computational.sampled, exec_compSim, absorbAdversary_dummy] using h κ r Z hw

end Cslib.Crypto.Protocols.UC
