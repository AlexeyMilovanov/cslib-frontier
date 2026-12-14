/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import CslibFrontier.Foundations.Semantics.LTS.PartialStep

/-!
# Peterson's Bounded-State `n`-Process Filter Lock: Definitions and Semantics

This module defines the states, actions, computable transition evaluators, and labelled transition
system (`filterLock`) of Peterson's `(n - 1)`-level `n`-process bounded-state filter lock over
atomic `Fin n`-valued read/write registers `level : Fin n → Fin n` and
`victim : Fin (n - 1) → Fin n` ([Peterson1981], Fig. 3, p. 116).

## Main definitions

* `Cslib.Distributed.MutualExclusion.FilterPhase`: per-process control state of Peterson's
  `n`-thread filter lock.
* `Cslib.Distributed.MutualExclusion.FilterState`: global state `(phase, level, victim)` over
  `Fin n`-valued registers, with `init`, `inCS`, `isTrying`, `atLevel`, `potential`, and
  `Reachable`.
* `Cslib.Distributed.MutualExclusion.FilterAction`: single-register atomic read/write actions of
  the filter lock.
* `Cslib.Distributed.MutualExclusion.nextAfterRoom`,
  `Cslib.Distributed.MutualExclusion.filterStep?`,
  `Cslib.Distributed.MutualExclusion.filterStepTrace?`: computable single-step and trace
  evaluators.
* `Cslib.Distributed.MutualExclusion.filterLock`: the `Cslib.LTS` of Peterson's `n`-process filter
  lock.

## References

* [G. L. Peterson, *Myths About the Mutual Exclusion Problem*][Peterson1981]
-/

public section

namespace Cslib.Distributed.MutualExclusion

open Cslib

/-- Per-process control phase of Peterson's `n`-process filter lock [Peterson1981]. -/
inductive FilterPhase (n : ℕ) where
  /-- Noncritical remainder section (`level[p] = 0`). -/
  | remainder
  /-- Ready at level `ℓ` (after `requestCS` at `ℓ = 0`, or after passing room `ℓ - 1`): poised to
  write `level[p] := ℓ + 1` (if `ℓ + 1 < n`) or enter `.cs` (when `n = 1`). -/
  | ready (ℓ : Fin n)
  /-- Poised to write `victim[r] := p` after setting `level[p] := r + 1`. -/
  | writeVictim (r : Fin (n - 1))
  /-- Waiting in room `r` (`level[p] = r + 1`), having confirmed `level[q] < r + 1` for each
  `q ∈ cleared`. -/
  | waitRoom (r : Fin (n - 1)) (cleared : Finset (Fin n))
  /-- Critical section (`CS`). -/
  | cs
  deriving @[expose] DecidableEq

namespace FilterPhase

variable {n : ℕ}

/-- Boolean test for trying phases (outside `.remainder` and `.cs`). -/
@[expose]
def isTrying : FilterPhase n → Bool
  | .remainder | .cs => false
  | .ready _ | .writeVictim _ | .waitRoom _ _ => true

/-- Process has strictly passed waiting room `r` and has not exited `.cs`. -/
@[expose]
def aboveRoom (r : Fin (n - 1)) : FilterPhase n → Bool
  | .remainder => false
  | .ready ℓ => decide (r.val + 1 ≤ ℓ.val)
  | .writeVictim r' => decide (r.val < r'.val)
  | .waitRoom r' _ => decide (r.val < r'.val)
  | .cs => true

/-- Bounded local progress rank of a `FilterPhase n`. -/
@[expose]
def potential : FilterPhase n → ℕ
  | .remainder => 0
  | .ready ℓ => ℓ.val * (n + 2) + 1
  | .writeVictim r => r.val * (n + 2) + 2
  | .waitRoom r cleared => r.val * (n + 2) + 3 + cleared.card
  | .cs => n * (n + 2)

end FilterPhase

/-- Global configuration of Peterson's `n`-process filter lock over bounded `Fin n` registers. -/
@[ext]
structure FilterState (n : ℕ) where
  /-- Per-process control phase. -/
  phase : Fin n → FilterPhase n
  /-- Bounded atomic register array `level : Fin n → Fin n`. -/
  level : Fin n → Fin n
  /-- Bounded atomic register array `victim : Fin (n - 1) → Fin n`. -/
  victim : Fin (n - 1) → Fin n

instance {n : ℕ} : DecidableEq (FilterState n) :=
  fun a b =>
    decidable_of_iff
      ((∀ p, a.phase p = b.phase p) ∧
        (∀ p, a.level p = b.level p) ∧
        (∀ r, a.victim r = b.victim r))
      ⟨fun ⟨hp, hl, hv⟩ => FilterState.ext (funext hp) (funext hl) (funext hv),
        fun h => h ▸ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

namespace FilterState

variable {n : ℕ}

/-- Initial quiescent configuration with all processes in `.remainder` and all registers `0`. -/
@[expose]
def init (n : ℕ) : FilterState n where
  phase _ := .remainder
  level p := ⟨0, p.pos⟩
  victim r := ⟨0, by have := r.isLt; omega⟩

/-- Process `p` is in its critical section (`CS`). -/
@[expose]
def inCS (s : FilterState n) (p : Fin n) : Prop :=
  s.phase p = .cs

/-- Process `p` is in its trying section. -/
@[expose]
def isTrying (s : FilterState n) (p : Fin n) : Prop :=
  (s.phase p).isTrying = true

instance (s : FilterState n) (p : Fin n) : Decidable (s.inCS p) :=
  inferInstanceAs (Decidable (s.phase p = .cs))

instance (s : FilterState n) (p : Fin n) : Decidable (s.isTrying p) :=
  inferInstanceAs (Decidable (_ = true))

/-- Processes that have reached filtered level `ℓ` (`0 ≤ ℓ < n`) and passed all wait rooms `< ℓ`. -/
@[expose]
def atLevel (s : FilterState n) : ℕ → Finset (Fin n)
  | 0 => Finset.univ
  | k + 1 =>
    if hk : k < n - 1 then
      Finset.univ.filter (fun p => (s.phase p).aboveRoom ⟨k, hk⟩ = true)
    else
      ∅

/-- Global progress potential summing `FilterPhase.potential` across all `n` processes. -/
@[expose]
def potential (s : FilterState n) : ℕ :=
  Finset.univ.sum fun p => (s.phase p).potential

end FilterState

/-- Single-register atomic actions of Peterson's `n`-process filter lock. -/
inductive FilterAction (n : ℕ) where
  /-- Process `p` leaves `.remainder` to acquire the lock. -/
  | requestCS (p : Fin n)
  /-- Single-process fast path (`n = 1`): enter `.cs` from `.ready 0` when there are `0` rooms. -/
  | enterCSOne (p : Fin n)
  /-- Process `p` atomically writes `level[p] := ℓ + 1` to enter waiting room `ℓ`. -/
  | setLevel (p : Fin n)
  /-- Process `p` atomically writes `victim[r] := p` in waiting room `r`. -/
  | setVictim (p : Fin n)
  /-- Process `p` atomically reads `victim[r]` in room `r` (advancing if `victim[r] ≠ p`). -/
  | checkVictim (p : Fin n)
  /-- Process `p` atomically reads `level[q]` (`q ≠ p`) in room `r`. -/
  | checkLevel (p q : Fin n)
  /-- Process `p` exits `.cs`, atomically resetting `level[p] := 0`. -/
  | exitCS (p : Fin n)
  deriving @[expose] DecidableEq

namespace FilterAction

variable {n : ℕ}

/-- Acting process of a `FilterAction`. -/
@[expose]
def actor : FilterAction n → Fin n
  | .requestCS p | .enterCSOne p | .setLevel p | .setVictim p
  | .checkVictim p | .checkLevel p _ | .exitCS p => p

end FilterAction

/-- Phase entered upon passing waiting room `r`: `.ready (r + 1)` if higher rooms remain, or `.cs`
directly when `r` is the final room `n - 2`. -/
@[expose]
def nextAfterRoom {n : ℕ} (r : Fin (n - 1)) : FilterPhase n :=
  if h : r.val + 2 < n then
    .ready ⟨r.val + 1, by omega⟩
  else
    .cs

/-- Computable single-step transition evaluator for Peterson's filter lock. -/
@[expose]
def filterStep? {n : ℕ} (s : FilterState n) (μ : FilterAction n) : Option (FilterState n) :=
  match μ with
  | .requestCS p =>
    if s.phase p = .remainder then
      some { s with phase := Function.update s.phase p (.ready ⟨0, p.pos⟩) }
    else none
  | .enterCSOne p =>
    match s.phase p with
    | .ready ℓ =>
      if ¬ (ℓ.val + 1 < n) then
        some { s with phase := Function.update s.phase p .cs }
      else none
    | _ => none
  | .setLevel p =>
    match s.phase p with
    | .ready ℓ =>
      if h : ℓ.val + 1 < n then
        some { s with
          phase := Function.update s.phase p (.writeVictim ⟨ℓ.val, by omega⟩)
          level := Function.update s.level p ⟨ℓ.val + 1, h⟩ }
      else none
    | _ => none
  | .setVictim p =>
    match s.phase p with
    | .writeVictim r =>
      some { s with
        phase := Function.update s.phase p (.waitRoom r ∅)
        victim := Function.update s.victim r p }
    | _ => none
  | .checkVictim p =>
    match s.phase p with
    | .waitRoom r _ =>
      if s.victim r ≠ p then
        some { s with phase := Function.update s.phase p (nextAfterRoom r) }
      else
        some s
    | _ => none
  | .checkLevel p q =>
    match s.phase p with
    | .waitRoom r cleared =>
      if q ≠ p then
        if (s.level q).val < r.val + 1 then
          let cleared' := insert q cleared
          if cleared' = Finset.univ.erase p then
            some { s with phase := Function.update s.phase p (nextAfterRoom r) }
          else
            some { s with phase := Function.update s.phase p (.waitRoom r cleared') }
        else
          some s
      else none
    | _ => none
  | .exitCS p =>
    if s.phase p = .cs then
      some { s with
        phase := Function.update s.phase p .remainder
        level := Function.update s.level p ⟨0, p.pos⟩ }
    else none

/-- Computable multi-step trace evaluator for `filterStep?`. -/
@[expose]
def filterStepTrace? {n : ℕ} (s : FilterState n) (μs : List (FilterAction n)) :
    Option (FilterState n) :=
  μs.foldlM filterStep? s

/-- Labelled transition system of Peterson's `n`-process filter lock [Peterson1981]. -/
@[expose]
def filterLock (n : ℕ) : LTS (FilterState n) (FilterAction n) where
  Tr s μ s' := filterStep? s μ = some s'

theorem filterStepTrace?_eq_some_iff {n : ℕ} {s s' : FilterState n} {μs : List (FilterAction n)} :
    filterStepTrace? s μs = some s' ↔ (filterLock n).MTr s μs s' :=
  LTS.foldlM_eq_some_iff_mTr filterStep? s s' μs

namespace FilterState

variable {n : ℕ}

/-- A `FilterState` is reachable if it is reachable from `FilterState.init n` in `filterLock n`. -/
@[expose]
def Reachable (s : FilterState n) : Prop :=
  (filterLock n).CanReach (FilterState.init n) s

theorem Reachable.init : (FilterState.init n).Reachable :=
  LTS.CanReach.refl (filterLock n) (FilterState.init n)

theorem Reachable.step {s s' : FilterState n} {μ : FilterAction n}
    (hr : s.Reachable) (htr : (filterLock n).Tr s μ s') : s'.Reachable := by
  obtain ⟨μs, hmtr⟩ := hr
  exact ⟨μs ++ [μ], hmtr.stepR (filterLock n) htr⟩

theorem Reachable.mTr {s s' : FilterState n} {μs : List (FilterAction n)}
    (hr : s.Reachable) (hmtr : (filterLock n).MTr s μs s') : s'.Reachable := by
  obtain ⟨μs₀, hmtr₀⟩ := hr
  exact ⟨μs₀ ++ μs, hmtr₀.comp (filterLock n) hmtr⟩

end FilterState

end Cslib.Distributed.MutualExclusion
