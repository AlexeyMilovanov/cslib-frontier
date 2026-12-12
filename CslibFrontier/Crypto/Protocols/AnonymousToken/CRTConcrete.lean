/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.AnonymousToken.CRTHazard

/-!
# Concrete Issue-to-Spend prefix-leakage attack bound for anonymous-token CRT witnesses

This module lifts the CRT Issue-to-Spend prefix-leakage break
(`CslibFrontier/Crypto/Protocols/AnonymousToken/CRTHazard.lean`) into the concrete
`Game.IndistinguishableWithin` framework (`CslibFrontier/Crypto/Game/Concrete.lean`):

* `CRTIssueSpendAdv`, `CRTIssueSpendWithinQueries`, `CRTIssueSpendWithinQueries.mono`:
  concrete oracle-query resource predicate for multi-argument `H5`-adaptive Issue-to-Spend
  distinguishers (bespoke because `Game.WithinQueries` handles `ℕ → List Bool → ProbOracleComp`
  rather than multi-argument `CRTIssueSpendAdv`).
* `crtIssueSpend_not_indistinguishableWithin`: unconditional concrete non-vacuity refutation
  whenever `Hsub * (F κ).submatrix (sub κ) id = 0`, `Hsub.mulVecLin` is surjective, `nf₁ κ ≠ nf₀ κ`,
  `kGates κ ≤ q`, and `ε κ q < 1 - ((2 : ℝ)⁻¹ ^ (nMask κ * rSub) + (2 : ℝ)⁻¹ ^ lam κ)`.

## Implementation notes

The concrete refutation constructs a point-supported distinguisher family that runs
`CRTHazard.crtIssueSpendAdversary (sub κ) Hsub` at parameter `κ` and returns `pure false`
elsewhere, then discharges `Game.IndistinguishableWithin.not_of_lt` directly from
`crtIssueSpendAdversary_isQueryBounded` and `crtIssueSpendAdversary_advantage_ge`.
-/

@[expose] public section

namespace Cslib.Crypto.AnonymousToken

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Unconditional concrete CRT Issue-to-Spend prefix-leakage break -/

section CRTHazardConcrete

open CRTHazard

/-- Type of `H5`-adaptive Issue-to-Spend prefix distinguishers parameterized by `κ`. -/
abbrev CRTIssueSpendAdv (IV : ℕ → Type) (nMult lam nMask kGates : ℕ → ℕ) : Type :=
  ∀ κ, CRTMaskTable (IV κ) (nMult κ) (lam κ) (nMask κ) →
    (Fin (kGates κ) → Fin (nMask κ) → ZMod 2) →
    CRTMaskTable (IV κ) (nMult κ) (lam κ) (nMask κ) →
    (Fin (kGates κ) → Fin (nMask κ) → ZMod 2) →
    (Fin (lam κ) → ZMod 2) → ProbOracleComp (H5Spec (IV κ) (nMult κ) (lam κ) (nMask κ)) Bool

variable {IV : ℕ → Type} {nMult lam nMask kGates : ℕ → ℕ}

/-- Query-budget resource predicate for `CRTIssueSpendAdv`: at `(κ, q)`, every execution of
`adv κ` makes at most `q` queries to `H5` for all input tables, active hashes, and nullifiers. -/
def CRTIssueSpendWithinQueries
    (κ q : ℕ) (adv : CRTIssueSpendAdv IV nMult lam nMask kGates) : Prop :=
  ∀ tbl₀ hAct₀ tbl₁ hAct₁ nf,
    (adv κ tbl₀ hAct₀ tbl₁ hAct₁ nf).IsQueryBounded q

/-- Increasing the query budget preserves `CRTIssueSpendWithinQueries`. -/
theorem CRTIssueSpendWithinQueries.mono
    {κ q q' : ℕ} {adv : CRTIssueSpendAdv IV nMult lam nMask kGates}
    (h : CRTIssueSpendWithinQueries κ q adv) (hq : q ≤ q') :
    CRTIssueSpendWithinQueries κ q' adv :=
  fun tbl₀ hAct₀ tbl₁ hAct₁ nf => (h tbl₀ hAct₀ tbl₁ hAct₁ nf).mono hq

/-- Unconditional concrete Issue-to-Spend prefix-leakage refutation: whenever at parameter `κ` a
single parity matrix `Hsub : Matrix (Fin rSub) (Fin (kGates κ)) (ZMod 2)` satisfies
`Hsub * (F κ).submatrix (sub κ) id = 0` with surjective `Hsub.mulVecLin`, `nf₁ κ ≠ nf₀ κ`, and
`kGates κ ≤ q`, the `kGates κ`-query distinguisher `crtIssueSpendAdversary (sub κ) Hsub` is
admissible at `(κ, q)` and refutes `Game.IndistinguishableWithin` for any bound
`(ε κ q : ℝ) < 1 - ((2 : ℝ)⁻¹ ^ (nMask κ * rSub) + (2 : ℝ)⁻¹ ^ lam κ)`. -/
theorem crtIssueSpend_not_indistinguishableWithin
    [∀ κ, Fintype (IV κ)] [∀ κ, DecidableEq (IV κ)]
    (sub : ∀ κ, Fin (kGates κ) ↪ Fin (nMult κ))
    (iv₀ iv₁ : ∀ κ, IV κ)
    (L0₀ L0₁ : ∀ κ, Fin (nMult κ) → Fin (lam κ) → ZMod 2)
    (active₀ active₁ : ∀ κ, Fin (nMult κ) → Bool)
    (F : ∀ κ, Matrix (Fin (nMult κ)) (Fin (lam κ)) (ZMod 2))
    (maskInput₀ maskInput₁ : ∀ κ, Fin (nMask κ) → Fin (lam κ) → ZMod 2)
    (nf₀ nf₁ : ∀ κ, Fin (lam κ) → ZMod 2)
    {ε : ℕ → ℕ → ℝ≥0} {κ rSub q : ℕ}
    (Hsub : Matrix (Fin rSub) (Fin (kGates κ)) (ZMod 2))
    (hHF : Hsub * (F κ).submatrix (sub κ) id = 0)
    (hsurj : Function.Surjective Hsub.mulVecLin)
    (hne : nf₁ κ ≠ nf₀ κ)
    (hq : kGates κ ≤ q)
    (hlt : (ε κ q : ℝ) < 1 - ((2 : ℝ)⁻¹ ^ (nMask κ * rSub) + (2 : ℝ)⁻¹ ^ lam κ)) :
    ¬ Game.IndistinguishableWithin
      (fun adv i => crtIssueSpendGame (sub i) (iv₀ i) (iv₁ i) (L0₀ i) (L0₁ i)
        (active₀ i) (active₁ i) (F i) (maskInput₀ i) (maskInput₁ i) (nf₀ i) (nf₁ i) (adv i)
        false)
      (fun adv i => crtIssueSpendGame (sub i) (iv₀ i) (iv₁ i) (L0₀ i) (L0₁ i)
        (active₀ i) (active₁ i) (F i) (maskInput₀ i) (maskInput₁ i) (nf₀ i) (nf₁ i) (adv i)
        true)
      CRTIssueSpendWithinQueries ε := by
  classical
  let adv : CRTIssueSpendAdv IV nMult lam nMask kGates := fun i =>
    if h : i = κ then h ▸ crtIssueSpendAdversary (sub κ) Hsub else fun _ _ _ _ _ => pure false
  have hadv : adv κ = crtIssueSpendAdversary (sub κ) Hsub := dite_eq_left rfl
  have hge := crtIssueSpendAdversary_advantage_ge (sub κ) Hsub (F κ) hHF hsurj
    (iv₀ κ) (iv₁ κ) (L0₀ κ) (L0₁ κ) (active₀ κ) (active₁ κ) (maskInput₀ κ) (maskInput₁ κ) hne
  refine Game.IndistinguishableWithin.not_of_lt κ q adv
    (CRTIssueSpendWithinQueries.mono
      (fun tbl₀ hAct₀ tbl₁ hAct₁ nf =>
        hadv.symm ▸ crtIssueSpendAdversary_isQueryBounded (sub κ) Hsub tbl₀ hAct₀ tbl₁ hAct₁ nf)
      hq) ?_
  rw [hadv]
  exact_mod_cast hlt.trans_le hge

end CRTHazardConcrete

end Cslib.Crypto.AnonymousToken
