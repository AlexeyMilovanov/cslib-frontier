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
* `Cslib.Crypto.postprocessSteps`: step schedule for keeping input around a subroutine call and
  applying a polynomial-time postprocessor.
* `Cslib.Crypto.oneCallControlSteps`, `Cslib.Crypto.oneCallControlProfile`: step schedule and
  lifted `ControlProfile` for one-call randomized reduction wrappers.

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
* `Cslib.Crypto.oneCallControlSteps_le`, `Cslib.Crypto.polynomiallyBounded_oneCallControlProfile`:
  monotonicity and polynomial closure of `oneCallControlSteps` / `oneCallControlProfile`.
* `Cslib.Crypto.exists_oneCallWrapper_controlTime`: adversary-independent finite-control lift
  across one-call randomized reduction wrappers (`samp`, `prep`, `post`).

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

/-- Step schedule achieved by keeping the input around a subroutine with step profile `t` and
applying a `gluePoly c d` pure postprocessor. -/
@[expose] def postprocessSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  seqTime (fun m => gluePoly c d m + stepEnvelope t m) (gluePoly c d)

private def postprocessControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := postprocessSteps c d B.profile

/-- Step schedule achieved by sampling auxiliary randomness, preprocessing one subroutine call,
and pure postprocessing. -/
@[expose] def oneCallControlSteps (c d : ℕ) (t : ℕ → ℕ) : ℕ → ℕ :=
  samplePrepareSteps c d (postprocessSteps c d (prepareSteps c d t))

/-- Finite-control profile lifted across a one-call randomized reduction wrapper. -/
@[expose] def oneCallControlProfile (kGlue sGlue c d : ℕ) (B : ControlProfile) :
    ControlProfile where
  tapes := B.tapes + kGlue
  states := B.states + sGlue
  profile := oneCallControlSteps c d B.profile

private theorem stepEnvelope_le_stepEnvelope {t₁ t₂ : ℕ → ℕ} {m₁ m₂ : ℕ}
    (ht : ∀ k, t₁ k ≤ t₂ k) (hm : m₁ ≤ m₂) :
    stepEnvelope t₁ m₁ ≤ stepEnvelope t₂ m₂ :=
  stepEnvelope_le fun k hk => (ht k).trans (le_stepEnvelope t₂ (hk.trans hm))

private theorem postprocessSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) :
    postprocessSteps c d t m ≤ postprocessSteps c' d' t' m := by
  refine seqTime_le (fun k => ?_) (fun k => gluePoly_mono hc hd le_rfl)
    (gluePoly_mono_right c' d') m
  have hg := gluePoly_mono hc hd (le_refl k)
  have hs := stepEnvelope_le_stepEnvelope ht (le_refl k)
  omega

private theorem polynomiallyBounded_postprocessSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) : PolynomiallyBounded (postprocessSteps c d t) :=
  polynomiallyBounded_seqTime
    ((polynomiallyBounded_gluePoly c d).add (polynomiallyBounded_stepEnvelope ht))
    (polynomiallyBounded_gluePoly c d)

private theorem samplePrepareSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) :
    samplePrepareSteps c d t m ≤ samplePrepareSteps c' d' t' m := by
  refine seqTime_le (fun k => Nat.mul_le_mul_left 2 (gluePoly_mono hc hd le_rfl))
    (fun k => ?_) (fun _ _ h => ?_) m
  · have hg := gluePoly_mono hc hd (le_refl k)
    have hs := stepEnvelope_le_stepEnvelope ht hg
    simp only [prepareSteps]
    omega
  · have h₁ := gluePoly_mono_right c' d' h
    have h₂ := stepEnvelope_mono t' h₁
    simp only [prepareSteps]
    omega

/-- Monotonicity of `oneCallControlSteps` in its polynomial constants and subroutine profile. -/
theorem oneCallControlSteps_le {c d c' d' : ℕ} {t t' : ℕ → ℕ} (hc : c ≤ c') (hd : d ≤ d')
    (ht : ∀ m, t m ≤ t' m) (m : ℕ) :
    oneCallControlSteps c d t m ≤ oneCallControlSteps c' d' t' m :=
  samplePrepareSteps_le hc hd (fun k => postprocessSteps_le hc hd (prepareSteps_le hc hd ht) k) m

private theorem polynomiallyBounded_oneCallControlSteps {c d : ℕ} {t : ℕ → ℕ}
    (ht : PolynomiallyBounded t) : PolynomiallyBounded (oneCallControlSteps c d t) :=
  polynomiallyBounded_samplePrepareSteps
    (polynomiallyBounded_postprocessSteps (polynomiallyBounded_prepareSteps ht))

/-- Polynomial closure of `oneCallControlProfile`. -/
theorem polynomiallyBounded_oneCallControlProfile {kGlue sGlue c d : ℕ} {B : ControlProfile}
    (hB : PolynomiallyBounded B.profile) :
    PolynomiallyBounded (oneCallControlProfile kGlue sGlue c d B).profile :=
  polynomiallyBounded_oneCallControlSteps hB

private theorem exists_withinControlProfile_postprocess {α β γ : Type}
    {input : α ↪ List Bool} {output : β ↪ List Bool} {final : γ ↪ List Bool}
    {post : α × β → γ} (hpost : ComputableInPolyTime post (encProd input output) final) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (program : α → ProbComp β),
        WithinControlProfile input output n B program →
        WithinControlProfile input final n (postprocessControlProfile kGlue sGlue c d B)
          (fun a => (fun b => post (a, b)) <$> program a) := by
  obtain ⟨t₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ :=
    exists_keep_controlTime (ComputableInPolyTime.of_eq (f := id) (encIn := input) fun _ => rfl)
  obtain ⟨t₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_pure_controlTime hpost
  let c := c₁ + c₂
  let d := d₁ + d₂
  refine ⟨t₁ + t₂ + 2, s₁ + s₂ + compOverheadStates, c, d, by omega, by omega,
    fun n B program hP => ?_⟩
  have hk : ComputesInControlTimeOn input (encProd input output) (t₁ + B.tapes) (s₁ + B.states)
      (fun a => gluePoly c d (input a).length + stepEnvelope B.profile (input a).length)
      (fun a => (fun b => (a, b)) <$> program a) :=
    (h1 hP).mono le_rfl le_rfl fun a => Nat.add_le_add
      (gluePoly_mono (Nat.le_add_right c₁ c₂) (Nat.le_add_right d₁ d₂) le_rfl)
      (le_stepEnvelope B.profile le_rfl)
  have hp : ComputesInControlTimeOn (encProd input output) final t₂ s₂
      (fun z => gluePoly c d (encProd input output z).length) (fun z => pure (post z)) :=
    h2.mono le_rfl le_rfl fun z =>
      gluePoly_mono (Nat.le_add_left c₂ c₁) (Nat.le_add_left d₂ d₁) le_rfl
  have hcomb := hk.bind_seqTime (t₁ := fun m => gluePoly c d m + stepEnvelope B.profile m)
    (gluePoly_mono_right c d) hp
  refine (hcomb.mono ?_ ?_ fun _ => le_rfl).congr fun a => ?_
  · dsimp only [postprocessControlProfile]; omega
  · dsimp only [postprocessControlProfile]; omega
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.bind_map, ← PMF.bind_pure_comp]
  rfl

/-- Adversary-independent finite-control lift across a one-call randomized reduction wrapper
(`samp`, `prep`, `post`). -/
theorem exists_oneCallWrapper_controlTime {S : Type} {encS : S ↪ List Bool}
    {samp : ℕ × List Bool → ProbComp S}
    {prep : (ℕ × List Bool) × S → ℕ × List Bool}
    {post : ((ℕ × List Bool) × S) × Bool → Bool}
    (hsamp : IsPPTOn (encProd encUnary encBits) encS samp)
    (hprep : ComputableInPolyTime prep (encProd (encProd encUnary encBits) encS)
      (encProd encUnary encBits))
    (hpost : ComputableInPolyTime post
      (encProd (encProd (encProd encUnary encBits) encS) encBool) encBool) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (n : ℕ) (B : ControlProfile) (adversary : Distinguisher),
        WithinDistinguisherControl n B adversary →
        WithinDistinguisherControl n (oneCallControlProfile kGlue sGlue c d B)
          fun m w => do
            let s ← samp (m, w)
            let accept ← adversary (prep ((m, w), s)).1 (prep ((m, w), s)).2
            return post (((m, w), s), accept) := by
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, h1⟩ := exists_prepare_controlTime hprep
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, h2⟩ := exists_withinControlProfile_postprocess hpost
  obtain ⟨k₃, s₃, c₃, d₃, hc₃, hd₃, h3⟩ :=
    exists_withinControlProfile_samplePrepare hsamp
      (ComputableInPolyTime.of_eq (f := id)
        (encIn := encProd (encProd encUnary encBits) encS) fun _ => rfl)
  let c := c₁ + c₂ + c₃
  let d := d₁ + d₂ + d₃
  refine ⟨(k₁ + 2) + k₂ + k₃, (s₁ + compOverheadStates) + s₂ + s₃, c, d,
    by omega, by omega, fun n B adversary hB => ?_⟩
  have hp1 : WithinControlProfile (encProd (encProd encUnary encBits) encS) encBool n
      (prepareControlProfile (k₁ + 2) (s₁ + compOverheadStates) c₁ d₁ B)
      (fun z => adversary (prep z).1 (prep z).2) :=
    (h1 hB).mono (by dsimp [prepareControlProfile]; omega)
      (by dsimp [prepareControlProfile]; omega) (fun _ => le_rfl)
  have hp2 := h2 n _ _ hp1
  have hp3 := h3 n _ _ hp2
  refine (hp3.mono ?_ ?_ fun z => ?_).congr ?_
  · dsimp [oneCallControlProfile, samplePrepareControlProfile, postprocessControlProfile,
      prepareControlProfile]; omega
  · dsimp [oneCallControlProfile, samplePrepareControlProfile, postprocessControlProfile,
      prepareControlProfile]; omega
  · exact samplePrepareSteps_le (by omega) (by omega)
      (fun m => postprocessSteps_le (by omega) (by omega)
        (prepareSteps_le (by omega) (by omega) (fun _ => le_rfl)) m) _
  · rintro ⟨m, w⟩
    simp only [id_eq, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
    exact congrArg _ (funext fun s => (PMF.bind_pure_comp _ _).symm)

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
