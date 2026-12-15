/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.AddressSpace.Defs

/-!
# CPU-independent problem specifications for address-space-based word RAMs

This module specifies computational problems purely as precondition/postcondition relations on
`Cslib.WordRAM.AddressSpaceStore` (`Cslib.WordRAM.AddressSpace.ProblemSpec`), with no mention of an
operation basis, register count, or CPU word width. Fixed-width (`Program.SolvesAt`,
`CPUModel.Solves`) and uniform-program (`UniformSolves`) realization contracts quantify over
halting derivations from `Cslib.WordRAM.AddressSpace.Halts` and transport without overhead
across basis simulations and address-space-capability weakening while keeping `pre` and `post`
fixed.

This module is original infrastructure for tracking issue `#13293` and stays completely independent
of `Cslib.DataStructure.StateTransitionSpec`.

## Main definitions

* `Cslib.WordRAM.AddressSpace.ProblemSpec`: CPU-independent relational specification over
  `AddressSpaceStore ι`.
* `Cslib.WordRAM.AddressSpace.Program.SolvesAt`: satisfaction of a `ProblemSpec` by a fixed program
  at a fixed CPU register width `w`.
* `Cslib.WordRAM.AddressSpace.CPUModel.Solves`: existence of a program for a given `CPUModel`
  solving a `ProblemSpec` within a given time bound.
* `Cslib.WordRAM.AddressSpace.UniformSolves`: input admissibility together with existence of a
  single program over `(B, r)` solving a `ProblemSpec` across all admitted `(w, addressSpaces)`
  pairs.

## Main results

* `Cslib.WordRAM.AddressSpace.Program.SolvesAt.mapSimulates`,
  `Cslib.WordRAM.AddressSpace.CPUModel.Solves.mapSimulates`,
  `Cslib.WordRAM.AddressSpace.UniformSolves.mapSimulates`: transport of solutions along
  `Basis.Simulates` keeping the specification and time bound unchanged.
* `Cslib.WordRAM.AddressSpace.Program.SolvesAt.weaken`,
  `Cslib.WordRAM.AddressSpace.CPUModel.Solves.weaken`,
  `Cslib.WordRAM.AddressSpace.UniformSolves.weaken`: transport of solutions along
  pointwise `≤` on `AddressSpaceSig` keeping the precondition, postcondition, and time bound
  unchanged.
* `Cslib.WordRAM.AddressSpace.UniformSolves.toCPUModel`: instantiation of a uniform solution at any
  width admitting every bounded input meeting the precondition.
-/

public section

namespace Cslib.WordRAM.AddressSpace

/-- A CPU-independent relational specification on address space stores typed by capability signature
`σ`. -/
structure ProblemSpec.{u} {ι : Type u} (σ : AddressSpaceSig ι) where
  /-- Precondition assumed of the initial address space store. -/
  pre : AddressSpaceStore ι → Prop
  /-- Postcondition relating the initial address space store to the halting address space store. -/
  post : AddressSpaceStore ι → AddressSpaceStore ι → Prop

variable {ι : Type*} {σ σ₁ σ₂ : AddressSpaceSig ι} {B B' : Basis} {r : ℕ}

/-- Program `p` solves `spec` at CPU width `w` within `time` steps when it halts satisfying
`spec.post s` from every bounded address space store `s` meeting `spec.pre s`. -/
@[expose] def Program.SolvesAt [DecidableEq ι] (w : ℕ) (p : Program σ B r)
    (spec : ProblemSpec σ) (time : AddressSpaceStore ι → ℕ) : Prop :=
  ∀ s, s.Bounded → spec.pre s → Halts w p (.init s) (spec.post s) (time s)

/-- `CPUModel` `M` solves `spec` within `time` steps if some program over `M`'s basis and register
count solves `spec` at `M.wordWidth`. -/
@[expose] def CPUModel.Solves [DecidableEq ι] (M : CPUModel)
    (spec : ProblemSpec σ) (time : AddressSpaceStore ι → ℕ) : Prop :=
  ∃ p : Program σ M.basis M.regs, p.SolvesAt M.wordWidth spec time

/-- Every bounded address space store meeting `spec.pre` admits at least one width under `allowed`,
and a single program over basis `B` and `r` registers uniformly solves `spec` on all admitted
`(w, s)` pairs within `time w s` steps. -/
@[expose] def UniformSolves [DecidableEq ι] (B : Basis) (r : ℕ)
    (allowed : ℕ → AddressSpaceStore ι → Prop) (spec : ProblemSpec σ)
    (time : ℕ → AddressSpaceStore ι → ℕ) : Prop :=
  (∀ s, s.Bounded → spec.pre s → ∃ w, allowed w s) ∧
    ∃ p : Program σ B r,
      ∀ w s, allowed w s → s.Bounded → spec.pre s →
        Halts w p (.init s) (spec.post s) (time w s)

/-- Transport `Program.SolvesAt` along a basis simulation with the same spec and time bound. -/
theorem Program.SolvesAt.mapSimulates [DecidableEq ι] {w : ℕ} {p : Program σ B r}
    {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℕ}
    (h : p.SolvesAt w spec time) (φ : B.Simulates B') :
    (p.mapSimulates φ).SolvesAt w spec time :=
  fun s hb hpre => (h s hb hpre).mapSimulates φ

/-- Transport `CPUModel.Solves` along a basis simulation with the same spec and time bound. -/
theorem CPUModel.Solves.mapSimulates [DecidableEq ι] {M : CPUModel}
    {spec : ProblemSpec σ} {time : AddressSpaceStore ι → ℕ}
    (h : M.Solves spec time) (φ : M.basis.Simulates B') :
    (⟨B', M.wordWidth, M.regs⟩ : CPUModel).Solves spec time :=
  match h with
  | ⟨p, hp⟩ => ⟨p.mapSimulates φ, hp.mapSimulates φ⟩

/-- Transport `UniformSolves` along a basis simulation with the same spec and time bound. -/
theorem UniformSolves.mapSimulates [DecidableEq ι] {allowed : ℕ → AddressSpaceStore ι → Prop}
    {spec : ProblemSpec σ} {time : ℕ → AddressSpaceStore ι → ℕ}
    (h : UniformSolves B r allowed spec time) (φ : B.Simulates B') :
    UniformSolves B' r allowed spec time :=
  match h with
  | ⟨hadm, p, hp⟩ =>
    ⟨hadm, p.mapSimulates φ, fun w s ha hb hpre => (hp w s ha hb hpre).mapSimulates φ⟩

/-- Transport `Program.SolvesAt` along address-space-capability weakening without altering `pre` or
`post`. -/
theorem Program.SolvesAt.weaken [DecidableEq ι] {w : ℕ} {p : Program σ₁ B r}
    {spec : ProblemSpec σ₁} {time : AddressSpaceStore ι → ℕ}
    (h : p.SolvesAt w spec time) (hσ : σ₁ ≤ σ₂) :
    (p.weaken hσ).SolvesAt w ⟨spec.pre, spec.post⟩ time :=
  fun s hb hpre => (h s hb hpre).weaken hσ

/-- Transport `CPUModel.Solves` along address-space-capability weakening without altering `pre` or
`post`. -/
theorem CPUModel.Solves.weaken [DecidableEq ι] {M : CPUModel}
    {spec : ProblemSpec σ₁} {time : AddressSpaceStore ι → ℕ}
    (h : M.Solves spec time) (hσ : σ₁ ≤ σ₂) :
    M.Solves (⟨spec.pre, spec.post⟩ : ProblemSpec σ₂) time :=
  match h with
  | ⟨p, hp⟩ => ⟨p.weaken hσ, hp.weaken hσ⟩

/-- Transport `UniformSolves` along address-space-capability weakening without altering `pre` or
`post`. -/
theorem UniformSolves.weaken [DecidableEq ι] {allowed : ℕ → AddressSpaceStore ι → Prop}
    {spec : ProblemSpec σ₁} {time : ℕ → AddressSpaceStore ι → ℕ}
    (h : UniformSolves B r allowed spec time) (hσ : σ₁ ≤ σ₂) :
    UniformSolves B r allowed (⟨spec.pre, spec.post⟩ : ProblemSpec σ₂) time :=
  match h with
  | ⟨hadm, p, hp⟩ => ⟨hadm, p.weaken hσ, fun w s ha hb hpre => (hp w s ha hb hpre).weaken hσ⟩

/-- Instantiate a uniform solution as a `CPUModel.Solves` witness at any width `w` admitting all
bounded inputs satisfying `spec.pre`. -/
theorem UniformSolves.toCPUModel [DecidableEq ι] {allowed : ℕ → AddressSpaceStore ι → Prop}
    {spec : ProblemSpec σ} {time : ℕ → AddressSpaceStore ι → ℕ}
    (h : UniformSolves B r allowed spec time) (w : ℕ)
    (hw : ∀ s, s.Bounded → spec.pre s → allowed w s) :
    (⟨B, w, r⟩ : CPUModel).Solves spec (time w) :=
  match h with
  | ⟨_, p, hp⟩ => ⟨p, fun s hb hpre => hp w s (hw s hb hpre) hb hpre⟩

end Cslib.WordRAM.AddressSpace

end
