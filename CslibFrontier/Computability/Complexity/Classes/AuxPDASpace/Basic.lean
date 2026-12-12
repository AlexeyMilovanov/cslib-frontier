/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogCFL

/-!
# Unbounded-time space-bounded auxiliary pushdown classes

Core definitions and basic inclusions for Cook's characterization of deterministic polynomial time
by logarithmic-space auxiliary pushdown automata [Cook1971]:

* Determinism (`Turing.AuxPDA.IsDeterministic`) and unbounded-time space-bounded recognition and
  decision (`Turing.AuxPDA.RecognizesInSpace`, `Turing.AuxPDA.DecidesInSpace`) on native
  `Turing.AuxPDA` machines (work tapes charged, stack uncharged).
* The complexity classes `Cslib.Complexity.AuxPDASpace` and `Cslib.Complexity.DetAuxPDASpace`,
  together with the immediate inclusions `DetAuxPDASpace s ⊆ AuxPDASpace s` and
  `LogCFL ⊆ AuxPDASpace(log₂ n)`.

## Main definitions

* `Turing.AuxPDA.IsDeterministic`: right-unique transition relation on `Turing.AuxPDA`.
* `Turing.AuxPDA.RecognizesInSpace`, `Turing.AuxPDA.DecidesInSpace`: space-only `AuxPDA`
  recognition and halting decision (stack uncharged, unbounded time).
* `Cslib.Complexity.AuxPDASpace`, `Cslib.Complexity.DetAuxPDASpace`: unbounded-time space-bounded
  nondeterministic and deterministic auxiliary pushdown complexity classes.

## Main results

* `Turing.AuxPDA.IsDeterministic.runsInSpace_of_haltingPath`,
  `Turing.AuxPDA.IsDeterministic.runsInTime_of_haltingPath`,
  `Turing.AuxPDA.IsDeterministic.accepts_iff_of_haltingPath`: a single halting computation path of
  a deterministic `AuxPDA` determines its space bound, halting time, and acceptance across all
  computation paths.
* `Cslib.Complexity.DetAuxPDASpace_subset_AuxPDASpace`: deterministic `AuxPDA` space lies in
  nondeterministic `AuxPDA` space.
* `Cslib.Complexity.LogCFL_subset_AuxPDASpace_log`: polynomial-clock `LogCFL` lies in
  unbounded-time `AuxPDASpace(log₂ n)`.

## Implementation notes

The determinism lemmas are split into individual single-conclusion theorems for space, time, and
acceptance so callers do not project out of bundled conjunctions. All three share the prefix
agreement helper `IsDeterministic.compPath_eq_of_le`.

## References

* [S. A. Cook, *Characterizations of Pushdown Machines in Terms of Time-Bounded Computers*,
  JACM 18(1), 1971][Cook1971]
* [I. H. Sudborough, *On the tape complexity of deterministic context-free languages*]
  [Sudborough1978]
-/

public section

namespace Turing.AuxPDA

variable {k : ℕ} {Symbol StackSym State : Type*}

/-- An `AuxPDA` is deterministic when every local view `(q, input, work, top)` determines at most
one permitted action. -/
@[expose] def IsDeterministic (M : AuxPDA k Symbol StackSym State) : Prop :=
  ∀ q inp work top act₁ act₂,
    M.Tr q inp work top act₁ → M.Tr q inp work top act₂ → act₁ = act₂

/-- `M` recognizes `A` within work space `s` relative to `enc` (stack uncharged, no time or
halting bound on non-accepting branches). -/
@[expose] def RecognizesInSpace {α : Type*} (M : AuxPDA k Bool StackSym State)
    (enc : α ↪ List Bool) (A : Set α) (s : α → ℕ) : Prop :=
  ∀ a, M.RunsInSpace (enc a) (s a) ∧ (a ∈ A ↔ M.Accepts (enc a))

/-- `M` decides `A` within work space `s` relative to `enc` (stack uncharged): every prefix stays
within work space `s`, every branch halts in some finite time, and `M` accepts precisely `A`. -/
@[expose] def DecidesInSpace {α : Type*} (M : AuxPDA k Bool StackSym State)
    (enc : α ↪ List Bool) (A : Set α) (s : α → ℕ) : Prop :=
  M.RecognizesInSpace enc A s ∧ ∀ a, ∃ t, M.RunsInTime (enc a) t

private theorem IsDeterministic.step_unique {input : List Symbol}
    {M : AuxPDA k Symbol StackSym State} (hdet : M.IsDeterministic)
    {c c₁ c₂ : Cfg k Symbol StackSym State input}
    (h₁ : M.Step c c₁) (h₂ : M.Step c c₂) : c₁ = c₂ := by
  cases hs : c.tapes.state with
  | none =>
    exact ((step_of_halt hs).mp h₁).trans ((step_of_halt hs).mp h₂).symm
  | some q =>
    simp only [Step, hs] at h₁ h₂
    obtain ⟨act₁, htr₁, ha₁⟩ := h₁
    obtain ⟨act₂, htr₂, ha₂⟩ := h₂
    have heq := hdet q _ _ _ act₁ act₂ htr₁ htr₂
    subst heq
    exact Option.some.inj (ha₁.symm.trans ha₂)

private theorem IsDeterministic.compPath_eq_of_le {input : List Symbol}
    {M : AuxPDA k Symbol StackSym State} (hdet : M.IsDeterministic)
    (p q : M.ComputationPath input) (i : ℕ)
    (hp : i < p.length + 1) (hq : i < q.length + 1) :
    p.toRunPath ⟨i, hp⟩ = q.toRunPath ⟨i, hq⟩ := by
  induction i with
  | zero => exact p.head_eq.trans q.head_eq.symm
  | succ i ih =>
    have hsp := p.toRunPath.step ⟨i, by omega⟩
    have hsq := q.toRunPath.step ⟨i, by omega⟩
    have hprev := ih (by omega) (by omega)
    exact hdet.step_unique (hprev ▸ hsp) hsq

private theorem IsDeterministic.mem_of_haltingPath {input : List Symbol}
    {M : AuxPDA k Symbol StackSym State} (hdet : M.IsDeterministic)
    {q : M.ComputationPath input} (hq : q.last.Halted)
    (p : M.ComputationPath input) (i : Fin (p.length + 1)) :
    p.toRunPath i ∈ q.toRunPath := by
  by_cases hle : i.val < q.length + 1
  · rw [hdet.compPath_eq_of_le p q i.val i.isLt hle]
    exact ⟨⟨i.val, hle⟩, rfl⟩
  · have hqlt : q.length < p.length + 1 := by omega
    have hqlast : p.toRunPath ⟨q.length, hqlt⟩ = q.last :=
      hdet.compPath_eq_of_le p q q.length hqlt (Nat.lt_succ_self _)
    have hq_take : q.length < (p.toRunPath.take i).length + 1 := by
      simp only [RelSeries.take]
      omega
    have hdrop : (p.toRunPath.take i).last = p.toRunPath ⟨q.length, hqlt⟩ :=
      RunPath.last_eq_of_halted (p.toRunPath.take i) ⟨q.length, hq_take⟩
        (by simpa only [RelSeries.take, hqlast] using hq)
    simp only [RelSeries.last_take] at hdrop
    rw [hdrop, hqlast]
    exact q.toRunPath.last_mem

/-- For a deterministic `AuxPDA`, every computation path visits only configurations on any halting
computation path `q`, so `q.space` bounds `M`'s work-tape space. -/
theorem IsDeterministic.runsInSpace_of_haltingPath {input : List Bool}
    {M : AuxPDA k Bool StackSym State} (hdet : M.IsDeterministic)
    (q : M.ComputationPath input) (hq : q.last.Halted) :
    M.RunsInSpace input q.space := fun p => by
  change ∑ j : Fin k, (RunPath.visitedByTapeHead p.toRunPath j).card ≤
    ∑ j : Fin k, (RunPath.visitedByTapeHead q.toRunPath j).card
  refine Finset.sum_le_sum fun j _ => Finset.card_le_card fun z hz => ?_
  obtain ⟨c, hc, rfl⟩ := (RunPath.mem_visitedByTapeHead p.toRunPath).mp hz
  obtain ⟨i, rfl⟩ := hc
  exact (RunPath.mem_visitedByTapeHead q.toRunPath).mpr ⟨_, hdet.mem_of_haltingPath hq p i, rfl⟩

/-- For a deterministic `AuxPDA`, any halting computation path `q` yields a uniform halting-time
bound `q.time` across all computation paths. -/
theorem IsDeterministic.runsInTime_of_haltingPath {input : List Bool}
    {M : AuxPDA k Bool StackSym State} (hdet : M.IsDeterministic)
    (q : M.ComputationPath input) (hq : q.last.Halted) :
    M.RunsInTime input q.time := fun p hp => by
  have hqlt : q.length < p.length + 1 := by
    simp only [ComputationPath.time, RunPath.time] at hp
    omega
  have hqlast : p.toRunPath ⟨q.length, hqlt⟩ = q.last :=
    hdet.compPath_eq_of_le p q q.length hqlt (Nat.lt_succ_self _)
  have hlast := RunPath.last_eq_of_halted p.toRunPath ⟨q.length, hqlt⟩ (hqlast ▸ hq)
  rw [hlast, hqlast]
  exact hq

/-- For a deterministic `AuxPDA`, acceptance on `input` is determined by the output of any halting
computation path `q`. -/
theorem IsDeterministic.accepts_iff_of_haltingPath {input : List Bool}
    {M : AuxPDA k Bool StackSym State} (hdet : M.IsDeterministic)
    (q : M.ComputationPath input) (hq : q.last.Halted) :
    M.Accepts input ↔ q.last.tapes.output = [true] := by
  constructor
  · rintro ⟨p, hphalt, hpout⟩
    by_cases hle : p.length ≤ q.length
    · have hplast : q.toRunPath ⟨p.length, by omega⟩ = p.last :=
        (hdet.compPath_eq_of_le p q p.length (Nat.lt_succ_self _) (by omega)).symm
      have hqeq := RunPath.last_eq_of_halted q.toRunPath ⟨p.length, by omega⟩ (hplast ▸ hphalt)
      rw [hqeq, hplast]
      exact hpout
    · have hqlast : p.toRunPath ⟨q.length, by omega⟩ = q.last :=
        hdet.compPath_eq_of_le p q q.length (by omega) (Nat.lt_succ_self _)
      have hpeq := RunPath.last_eq_of_halted p.toRunPath ⟨q.length, by omega⟩ (hqlast ▸ hq)
      rw [hpeq, hqlast] at hpout
      exact hpout
  · intro hout
    exact ⟨q, hq, hout⟩

end Turing.AuxPDA

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.AuxPDA

variable {α : Type} {enc : α ↪ List Bool}

/-- **Nondeterministic space-bounded auxiliary pushdown complexity** [Cook1971]: languages decided
by a finite-state, finite-stack-alphabet binary `AuxPDA` within work space `O(s n)` (stack
uncharged, unbounded halting time). -/
@[expose] def AuxPDASpace (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (StackSym State : Type) (_ : Finite StackSym) (_ : Finite State)
    (M : AuxPDA k Bool StackSym State) (c₁ c₂ : ℕ),
    M.DecidesInSpace enc A fun a => c₁ * s (enc a).length + c₂}

/-- **Deterministic space-bounded auxiliary pushdown complexity** [Cook1971]: languages decided by
a deterministic finite-state, finite-stack-alphabet binary `AuxPDA` within work space `O(s n)`
(stack uncharged, unbounded halting time). -/
@[expose] def DetAuxPDASpace (enc : α ↪ List Bool) (s : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (StackSym State : Type) (_ : Finite StackSym) (_ : Finite State)
    (M : AuxPDA k Bool StackSym State) (c₁ c₂ : ℕ),
    M.IsDeterministic ∧ M.DecidesInSpace enc A fun a => c₁ * s (enc a).length + c₂}

/-- Deterministic `AuxPDA` space is contained in nondeterministic `AuxPDA` space. -/
theorem DetAuxPDASpace_subset_AuxPDASpace (s : ℕ → ℕ) :
    DetAuxPDASpace enc s ⊆ AuxPDASpace enc s := by
  rintro A ⟨k, StackSym, State, hst, hfin, M, c₁, c₂, -, hdec⟩
  exact ⟨k, StackSym, State, hst, hfin, M, c₁, c₂, hdec⟩

/-- Polynomial-clock `LogCFL` lies inside unbounded-time `AuxPDASpace(log₂ n)`. -/
theorem LogCFL_subset_AuxPDASpace_log : LogCFL enc ⊆ AuxPDASpace enc Nat.log2 := by
  rintro A ⟨k, StackSym, State, hst, hfin, M, c, t, -, hdec⟩
  refine ⟨k, StackSym, State, hst, hfin, M, c, c, fun a => ?_, fun a => ?_⟩
  · obtain ⟨hsp, -, hacc⟩ := hdec a
    have hmul : c * (Nat.log2 (enc a).length + 1) ≤ c * Nat.log2 (enc a).length + c := by
      rw [Nat.mul_add, Nat.mul_one]
    exact ⟨hsp.mono hmul, hacc⟩
  · obtain ⟨-, htm, -⟩ := hdec a
    exact ⟨t a, htm⟩

end Cslib.Complexity
