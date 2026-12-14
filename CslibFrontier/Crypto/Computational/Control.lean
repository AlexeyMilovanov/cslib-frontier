/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Game.Concrete

/-!
# Finite-control bounds for computational distinguishers

Specializes `ControlTime.WithinControlProfile`
(`CslibFrontier.Computability.Probabilistic.ControlTime.Composition`) to
`Cslib.Crypto.Distinguisher` over `encProd encUnary encBits` (`WithinDistinguisherControl`), and
provides asymptotic recovery of `Cslib.Crypto.ComputationallyIndistinguishable` when the concrete
advantage bound is negligible along every polynomially bounded step profile
(`indistinguishable_of_controlWithin`).

Both `WithinDistinguisherControl` and `indistinguishable_of_controlWithin` are original library
infrastructure bridging `ControlTime` finite-control resources to the uniform `Distinguisher` /
`ComputationallyIndistinguishable` definitions ([BonehShoup2023], Section 3.11, Definition 3.4,
p. 82).

## Main definitions

* `Cslib.Crypto.WithinDistinguisherControl`: finite-control `ControlProfile` admissibility predicate
  for `Cslib.Crypto.Distinguisher`.
* `Cslib.Crypto.WithinDistinguisherControlUpTo`: bounded-length scalar `StageControlBudget`
  admissibility predicate for `Cslib.Crypto.Distinguisher`.

## Main results

* `Cslib.Crypto.indistinguishable_of_controlWithin`: recover uniform strict-PPT
  `ComputationallyIndistinguishable` from negligible finite-control `WithinDistinguisherControl`
  bounds.
* `Cslib.Crypto.withinDistinguisherControlUpTo_mono_maxLen`,
  `Cslib.Crypto.withinDistinguisherControlUpTo_mono_budget`,
  `Cslib.Crypto.exists_withinDistinguisherControl_map`,
  `Cslib.Crypto.exists_withinDistinguisherControl_pairMap`: bounded-length monotonicity and
  single- and pair-map polynomial preparation lifts for `WithinDistinguisherControl` and
  `WithinDistinguisherControlUpTo`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 3.11 (Definition 3.4, p. 82) for the underlying uniform indistinguishability notion
  (`WithinDistinguisherControl` and `indistinguishable_of_controlWithin` are original formalization
  infrastructure).
-/

public section

namespace Cslib.Crypto

open Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-- A `Distinguisher` runs within the finite-control profile `B` (`B.tapes`, `B.states`,
`B.profile`) on `encProd encUnary encBits (n, word)`. -/
abbrev WithinDistinguisherControl (_n : ℕ) (B : ControlProfile)
    (adversary : Distinguisher) : Prop :=
  WithinControlProfile (encProd encUnary encBits) encBool _n B fun x => adversary x.1 x.2

/-- Recover uniform strict-PPT `ComputationallyIndistinguishable` from finite-control concrete
`WithinDistinguisherControl` bounds whose error surface is negligible for every polynomially
bounded step profile (`#11120`). -/
theorem indistinguishable_of_controlWithin {left right : ℕ → PMF (List Bool)}
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.IndistinguishableWithin
      (fun adversary n => distinguishingGame (left n) (adversary n))
      (fun adversary n => distinguishingGame (right n) (adversary n))
      WithinDistinguisherControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun n => ε n B) :
    ComputationallyIndistinguishable left right := by
  intro adversary hadversary
  obtain ⟨B, hb, hw⟩ := exists_withinControlProfile_of_isPPTOn hadversary
  exact negligible_of_le (hneg B hb) fun n => hconc n B adversary (hw n)

/-- Bounded-length scalar `StageControlBudget` admissibility for word-level distinguishers. -/
abbrev WithinDistinguisherControlUpTo (maxLen : ℕ → ℕ) (n : ℕ) (b : StageControlBudget)
    (adversary : Distinguisher) : Prop :=
  WithinControlProfileUpTo (encProd encUnary encBits) encBool maxLen n b
    fun x => adversary x.1 x.2

/-- Shrinking the input length cap preserves `WithinDistinguisherControlUpTo`. -/
theorem withinDistinguisherControlUpTo_mono_maxLen {maxLen₁ maxLen₂ : ℕ → ℕ} {n : ℕ}
    {b : StageControlBudget} {W : Distinguisher}
    (h : WithinDistinguisherControlUpTo maxLen₂ n b W) (hle : maxLen₁ n ≤ maxLen₂ n) :
    WithinDistinguisherControlUpTo maxLen₁ n b W := by
  obtain ⟨T, hT, hctrl⟩ := h
  exact ⟨T, fun m hm => hT m (hm.trans hle), hctrl⟩

/-- Enlarging the scalar `StageControlBudget` preserves `WithinDistinguisherControlUpTo`. -/
theorem withinDistinguisherControlUpTo_mono_budget {maxLen : ℕ → ℕ} {n : ℕ}
    {b₁ b₂ : StageControlBudget} {W : Distinguisher}
    (h : WithinDistinguisherControlUpTo maxLen n b₁ W) (hle : b₁.Le b₂) :
    WithinDistinguisherControlUpTo maxLen n b₂ W := by
  obtain ⟨T, hT, hctrl⟩ := h
  exact ⟨T, fun m hm => (hT m hm).trans hle.2.2, hctrl.mono hle.1 hle.2.1 fun _ => le_rfl⟩

/-- Lift finite-control distinguisher admissibility (`WithinDistinguisherControl` and
`WithinDistinguisherControlUpTo`) across any deterministic polynomial-time word transformation
`f : ℕ × List Bool → List Bool`, with uniform `(kGlue, sGlue, c, d)` overheads independent of the
adversary and security parameter. -/
theorem exists_withinDistinguisherControl_map {f : ℕ × List Bool → List Bool}
    (hf : ComputableInPolyTime f (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      (∀ n B adversary, WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (prepareControlProfile kGlue sGlue c d B)
          fun κ w => adversary κ (f (κ, w))) ∧
      (∀ maxLen n b adversary,
        WithinDistinguisherControlUpTo (fun k => gluePoly c d (maxLen k)) n b adversary →
        WithinDistinguisherControlUpTo maxLen n
          (prepareControlBudget kGlue sGlue c d maxLen b n)
          fun κ w => adversary κ (f (κ, w))) := by
  have hprep : ComputableInPolyTime (fun p : ℕ × List Bool => (p.1, f p))
      (encProd encUnary encBits) (encProd encUnary encBits) :=
    (ComputableInPolyTime.fst encUnary encBits).prod hf
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hprof, hup⟩ :=
    exists_withinControlProfile_prepare_upTo
      (input := encProd encUnary encBits) (target := encProd encUnary encBits)
      (output := encBool) hprep
  exact ⟨kGlue, sGlue, c, d, hc, hd,
    fun n B adversary hW => hprof n B (fun x => adversary x.1 x.2) hW,
    fun maxLen n b adversary hW => hup maxLen n b (fun x => adversary x.1 x.2) hW⟩

/-- Combine two deterministic polynomial-time word maps `(f₀, f₁)` into a single shared overhead
tuple `(kGlue, sGlue, c, d)` (`1 ≤ c`, `1 ≤ d`) suitable for symmetric two-message hybrids without
requiring error monotonicity. -/
theorem exists_withinDistinguisherControl_pairMap {f₀ f₁ : ℕ × List Bool → List Bool}
    (hf₀ : ComputableInPolyTime f₀ (encProd encUnary encBits) encBits)
    (hf₁ : ComputableInPolyTime f₁ (encProd encUnary encBits) encBits) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      (∀ n B adversary, WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (prepareControlProfile kGlue sGlue c d B)
          (fun κ w => adversary κ (f₀ (κ, w))) ∧
        WithinDistinguisherControl n (prepareControlProfile kGlue sGlue c d B)
          (fun κ w => adversary κ (f₁ (κ, w)))) ∧
      (∀ maxLen n b adversary,
        WithinDistinguisherControlUpTo (fun k => gluePoly c d (maxLen k)) n b adversary →
        WithinDistinguisherControlUpTo maxLen n
          (prepareControlBudget kGlue sGlue c d maxLen b n)
          (fun κ w => adversary κ (f₀ (κ, w))) ∧
        WithinDistinguisherControlUpTo maxLen n
          (prepareControlBudget kGlue sGlue c d maxLen b n)
          (fun κ w => adversary κ (f₁ (κ, w)))) := by
  obtain ⟨k₀, s₀, c₀, d₀, hc₀, hd₀, hprof₀, hup₀⟩ := exists_withinDistinguisherControl_map hf₀
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hprof₁, hup₁⟩ := exists_withinDistinguisherControl_map hf₁
  let kG := max k₀ k₁
  let sG := max s₀ s₁
  let cG := max c₀ c₁
  let dG := max d₀ d₁
  have htar₀ (maxLen : ℕ → ℕ) (n : ℕ) :
      gluePoly c₀ d₀ (maxLen n) ≤ gluePoly cG dG (maxLen n) :=
    gluePoly_mono (le_max_left c₀ c₁) (le_max_left d₀ d₁) le_rfl
  have htar₁ (maxLen : ℕ → ℕ) (n : ℕ) :
      gluePoly c₁ d₁ (maxLen n) ≤ gluePoly cG dG (maxLen n) :=
    gluePoly_mono (le_max_right c₀ c₁) (le_max_right d₀ d₁) le_rfl
  refine ⟨kG, sG, cG, dG, hc₀.trans (le_max_left _ _), hd₀.trans (le_max_left _ _),
    fun n B adv hW => ⟨?_, ?_⟩, fun maxLen n b adv hW => ⟨?_, ?_⟩⟩
  · exact (hprof₀ n B adv hW).mono (Nat.add_le_add_left (le_max_left _ _) _)
      (Nat.add_le_add_left (le_max_left _ _) _)
      fun _ => prepareSteps_le (le_max_left _ _) (le_max_left _ _) (fun _ => le_rfl) _
  · exact (hprof₁ n B adv hW).mono (Nat.add_le_add_left (le_max_right _ _) _)
      (Nat.add_le_add_left (le_max_right _ _) _)
      fun _ => prepareSteps_le (le_max_right _ _) (le_max_right _ _) (fun _ => le_rfl) _
  · exact withinDistinguisherControlUpTo_mono_budget
      (hup₀ maxLen n b adv (withinDistinguisherControlUpTo_mono_maxLen hW (htar₀ maxLen n)))
      ⟨Nat.add_le_add_left (le_max_left _ _) _, Nat.add_le_add_left (le_max_left _ _) _,
        prepareSteps_le (le_max_left _ _) (le_max_left _ _) (fun _ => le_rfl) _⟩
  · exact withinDistinguisherControlUpTo_mono_budget
      (hup₁ maxLen n b adv (withinDistinguisherControlUpTo_mono_maxLen hW (htar₁ maxLen n)))
      ⟨Nat.add_le_add_left (le_max_right _ _) _, Nat.add_le_add_left (le_max_right _ _) _,
        prepareSteps_le (le_max_right _ _) (le_max_right _ _) (fun _ => le_rfl) _⟩

end Cslib.Crypto
