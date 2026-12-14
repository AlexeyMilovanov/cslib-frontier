/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Function.Basic

/-!
# Shared Honest-Submitter Write-Once Latch Relation

Shared step relation `SubmitLatchRel` used by single-sender/single-dealer ideal UC functionalities
(`fbc` in `Broadcast.lean` and `fvss` in `VSS.lean`) whose state tracks a fixed submitter-honesty
predicate `honest : S → Prop`, a write-once `submitted : S → Option M` field, and a write-once
`outcome : S → Option (Option M)` field that, when the submitter is honest, can only latch
`some m` for the recorded `submitted = some m`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SubmitLatchRel`: reflexive, transitive per-activation relation for an
  honest-submitter write-once latch.

## Interface

This module provides only the `SubmitLatchRel` definition and its step-preservation interface (no
standalone main results):

* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.refl`, `Cslib.Crypto.Protocols.UC.SubmitLatchRel.trans`:
  reflexivity and transitivity of `SubmitLatchRel`.
* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.of_eq`: preservation under transitions leaving
  `honest`, `submitted`, and `outcome` unchanged.
* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.submit`: preservation when an honest or corrupt
  submitter records `submitted` while `submitted` is `none` and `outcome` is unchanged.
* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.finalize`: preservation when finalizing an existing
  `submitted = some m` into `outcome := some (some m)`.
* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.corruptLatch`: preservation when a corrupt submitter
  latches `outcome` while `outcome` is `none`.
* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.honest_outcome_of_none`: honest-submitter validity
  from any state with `honest s₁` and `outcome s₁ = none`.
* `Cslib.Crypto.Protocols.UC.SubmitLatchRel.honest_outcome_eq_of_submitted`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchRel.outcome_eq_of_branch`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchRel.comap`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchRel.update`,
  `Cslib.Crypto.Protocols.UC.SubmitLatchRel.foldl`: pre-submitted outcome pinning, post-latch
  branching agreement, contravariant state pullback, indexed `Function.update` preservation, and
  finite-trace `List.foldl` preservation.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-- Reflexive, transitive per-activation invariant of an honest-submitter write-once latch:
- `honest_iff`: submitter honesty (`honest`) is preserved across transitions;
- `submitted_mono`: `submitted` is write-once;
- `outcome_mono`: `outcome` is write-once;
- `honest_outcome`: when the submitter is honest (`honest s₁`), any latched `outcome` equals
  `some m` for the recorded `submitted = some m`. -/
structure SubmitLatchRel {S M : Type} (honest : S → Prop) (submitted : S → Option M)
    (outcome : S → Option (Option M)) (s₁ s₂ : S) : Prop where
  honest_iff : honest s₂ ↔ honest s₁
  submitted_mono : ∀ m, submitted s₁ = some m → submitted s₂ = some m
  outcome_mono : ∀ v, outcome s₁ = some v → outcome s₂ = some v
  honest_outcome : honest s₁ →
    (∀ v, outcome s₁ = some v → ∃ m, submitted s₁ = some m ∧ v = some m) →
    ∀ v, outcome s₂ = some v → ∃ m, submitted s₂ = some m ∧ v = some m

namespace SubmitLatchRel

/-- `SubmitLatchRel` is reflexive. -/
theorem refl {S M : Type} (honest : S → Prop) (submitted : S → Option M)
    (outcome : S → Option (Option M)) (s : S) :
    SubmitLatchRel honest submitted outcome s s :=
  ⟨Iff.rfl, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-- `SubmitLatchRel` is transitive. -/
theorem trans {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {a b c : S}
    (hab : SubmitLatchRel honest submitted outcome a b)
    (hbc : SubmitLatchRel honest submitted outcome b c) :
    SubmitLatchRel honest submitted outcome a c :=
  ⟨hbc.honest_iff.trans hab.honest_iff,
    fun m hm => hbc.submitted_mono m (hab.submitted_mono m hm),
    fun v hv => hbc.outcome_mono v (hab.outcome_mono v hv),
    fun ha hinv => hbc.honest_outcome (hab.honest_iff.mpr ha) (hab.honest_outcome ha hinv)⟩

/-- Any transition preserving `honest`, `submitted`, and `outcome` satisfies `SubmitLatchRel`. -/
theorem of_eq {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ : S} (hhon : honest s₂ ↔ honest s₁)
    (hsub : submitted s₂ = submitted s₁) (hout : outcome s₂ = outcome s₁) :
    SubmitLatchRel honest submitted outcome s₁ s₂ :=
  ⟨hhon, fun _ h => hsub ▸ h, fun _ h => hout ▸ h, fun _ hinv v hv => by
    obtain ⟨m, hm, rfl⟩ := hinv v (hout ▸ hv)
    exact ⟨m, hsub ▸ hm, rfl⟩⟩

/-- Recording a submission while `submitted` is `none` and `outcome` is unchanged preserves
`SubmitLatchRel`. -/
theorem submit {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ : S} (hhon : honest s₂ ↔ honest s₁)
    (hsub : (submitted s₁).isNone = true) (hout' : outcome s₂ = outcome s₁) :
    SubmitLatchRel honest submitted outcome s₁ s₂ :=
  ⟨hhon,
    (fun _ hm => by rw [Option.isNone_iff_eq_none.mp hsub] at hm; cases hm),
    (fun _ hv => hout' ▸ hv),
    (fun _ hinv v hv => by
      have ⟨m, hm, _⟩ := hinv v (hout' ▸ hv)
      rw [Option.isNone_iff_eq_none.mp hsub] at hm; cases hm)⟩

/-- Finalizing `submitted = some m` into `outcome = some (some m)` while `outcome` is `none`
preserves `SubmitLatchRel`. -/
theorem finalize {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ : S} {m : M} (hhon : honest s₂ ↔ honest s₁)
    (hsub : submitted s₁ = some m) (hout : (outcome s₁).isNone = true)
    (hsub' : submitted s₂ = submitted s₁) (hout' : outcome s₂ = some (some m)) :
    SubmitLatchRel honest submitted outcome s₁ s₂ :=
  ⟨hhon,
    (fun _ hm => hsub' ▸ hm),
    (fun _ hv => by rw [Option.isNone_iff_eq_none.mp hout] at hv; cases hv),
    (fun _ _ _ hv => ⟨m, hsub'.trans hsub, Option.some.inj (hout' ▸ hv).symm⟩)⟩

/-- Latching `outcome` by a dishonest submitter (`¬ honest s₁`) while `outcome` is `none` preserves
`SubmitLatchRel`. -/
theorem corruptLatch {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ : S} (hhon : honest s₂ ↔ honest s₁)
    (hnot : ¬ honest s₁) (hout : (outcome s₁).isNone = true)
    (hsub' : submitted s₂ = submitted s₁) : SubmitLatchRel honest submitted outcome s₁ s₂ :=
  ⟨hhon,
    (fun _ hm => hsub' ▸ hm),
    (fun _ hv => by rw [Option.isNone_iff_eq_none.mp hout] at hv; cases hv),
    (fun h => absurd h hnot)⟩

/-- Starting from any state `s₁` with `honest s₁` and `outcome s₁ = none`, any outcome reached
along a `SubmitLatchRel`-preserving transition equals `some m` for `submitted s₂ = some m`. -/
theorem honest_outcome_of_none {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ : S}
    (hrel : SubmitLatchRel honest submitted outcome s₁ s₂) (hhon : honest s₁)
    (hout : outcome s₁ = none) {v : Option M} (hv : outcome s₂ = some v) :
    ∃ m, submitted s₂ = some m ∧ v = some m :=
  hrel.honest_outcome hhon (fun _ h => by rw [hout] at h; cases h) v hv

/-- If `s₁` is honest, unlatched (`outcome s₁ = none`), and has recorded `submitted s₁ = some m`,
then any `SubmitLatchRel`-reachable state `s₂` with `outcome s₂ = some v` preserves
`submitted s₂ = some m` and latches `v = some m`. -/
theorem honest_outcome_eq_of_submitted {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ : S} {m : M} {v : Option M}
    (hrel : SubmitLatchRel honest submitted outcome s₁ s₂) (hhon : honest s₁)
    (hnone : outcome s₁ = none) (hsub : submitted s₁ = some m) (hv : outcome s₂ = some v) :
    submitted s₂ = some m ∧ v = some m := by
  have hsub₂ := hrel.submitted_mono m hsub
  obtain ⟨m', hm', rfl⟩ := hrel.honest_outcome_of_none hhon hnone hv
  rw [hsub₂] at hm'
  exact ⟨hsub₂, congrArg some (Option.some.inj hm'.symm)⟩

/-- Once `outcome s₁ = some v`, any two states `s₂` and `s₃` reachable from `s₁` via
`SubmitLatchRel` agree on `outcome`. -/
theorem outcome_eq_of_branch {S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} {s₁ s₂ s₃ : S} {v : Option M}
    (hout : outcome s₁ = some v)
    (h₁₂ : SubmitLatchRel honest submitted outcome s₁ s₂)
    (h₁₃ : SubmitLatchRel honest submitted outcome s₁ s₃) :
    outcome s₂ = outcome s₃ :=
  (h₁₂.outcome_mono v hout).trans (h₁₃.outcome_mono v hout).symm

/-- Contravariant pullback of `SubmitLatchRel` along a state projection `f : T → S`. -/
theorem comap {S T M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} (f : T → S) {t₁ t₂ : T}
    (h : SubmitLatchRel honest submitted outcome (f t₁) (f t₂)) :
    SubmitLatchRel (fun t => honest (f t)) (fun t => submitted (f t))
      (fun t => outcome (f t)) t₁ t₂ :=
  ⟨h.honest_iff, h.submitted_mono, h.outcome_mono, h.honest_outcome⟩

/-- Pointwise `Function.update` preserves an indexed family of `SubmitLatchRel` invariants. -/
theorem update {ι S M : Type} [DecidableEq ι] {honest : S → Prop}
    {submitted : S → Option M} {outcome : S → Option (Option M)} (f : ι → S) (i : ι) {s' : S}
    (h : SubmitLatchRel honest submitted outcome (f i) s') :
    ∀ j, SubmitLatchRel honest submitted outcome (f j) (Function.update f i s' j) := by
  intro j
  by_cases hj : j = i
  · subst hj; simpa [Function.update_self] using h
  · simp [Function.update_of_ne hj, SubmitLatchRel.refl]

/-- Folding a list of `SubmitLatchRel`-preserving transitions preserves `SubmitLatchRel`. -/
theorem foldl {α S M : Type} {honest : S → Prop} {submitted : S → Option M}
    {outcome : S → Option (Option M)} (step : α → S → S)
    (hstep : ∀ a s, SubmitLatchRel honest submitted outcome s (step a s))
    (as : List α) (s : S) :
    SubmitLatchRel honest submitted outcome s (as.foldl (fun acc a => step a acc) s) := by
  induction as generalizing s with
  | nil => exact SubmitLatchRel.refl _ _ _ _
  | cons a as ih => exact (hstep a s).trans (ih (step a s))

end SubmitLatchRel

end Cslib.Crypto.Protocols.UC
