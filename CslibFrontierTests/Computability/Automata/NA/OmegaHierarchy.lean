/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import Cslib.Computability.Languages.ExampleEventuallyZero
public import CslibFrontier.Computability.Automata.NA.OmegaHierarchy

/-!
# Client tests for `CslibFrontier.Computability.Automata.NA.OmegaHierarchy`

Concrete non-vacuous witnesses, computable `NA.Buchi.decideNonempty` and `NA.GenBuchi.toBuchi`
evaluations via `decide`, boundary cases (`Empty` state type, `Empty` alphabet, `k = 0` generalized
Büchi, unreachable accept cycle), and instantiations of all `IsRegular.iff_na_*` equivalences,
`coBuchi_strict_separation`, and `NA.Buchi.nonempty_iff_bounded_lasso`.
-/

public section

namespace CslibFrontierTests.Computability.Automata.NA.OmegaHierarchy

open Filter Cslib Cslib.Automata Cslib.Automata.NA Cslib.ωSequence Cslib.ωLanguage ωAcceptor

/-! ### Computable `NA.Buchi.decideNonempty` checks and boundary cases -/

private def eventuallyAllTrueNBA : NA.Buchi Bool Bool where
  Tr q a q' := if q = false then q' = false ∨ (a = true ∧ q' = true) else a = true ∧ q' = true
  start := {q | q = false}
  accept := {q | q = true}

private instance : DecidablePred (· ∈ eventuallyAllTrueNBA.start) := fun q =>
  inferInstanceAs (Decidable (q = false))

private instance : DecidablePred (· ∈ eventuallyAllTrueNBA.accept) := fun q =>
  inferInstanceAs (Decidable (q = true))

private instance (q a q' : Bool) : Decidable (eventuallyAllTrueNBA.Tr q a q') :=
  inferInstanceAs (Decidable (if q = false then q' = false ∨ (a = true ∧ q' = true)
    else a = true ∧ q' = true))

example : eventuallyAllTrueNBA.decideNonempty = true := by decide

example : (language eventuallyAllTrueNBA).toSet.Nonempty :=
  (NA.Buchi.decideNonempty_eq_true_iff eventuallyAllTrueNBA).mp (by decide)

private def noAcceptCycleNBA : NA.Buchi Bool Bool where
  Tr q _ q' := q = false ∧ q' = true
  start := {q | q = false}
  accept := {q | q = true}

private instance : DecidablePred (· ∈ noAcceptCycleNBA.start) := fun q =>
  inferInstanceAs (Decidable (q = false))

private instance : DecidablePred (· ∈ noAcceptCycleNBA.accept) := fun q =>
  inferInstanceAs (Decidable (q = true))

private instance (q a q' : Bool) : Decidable (noAcceptCycleNBA.Tr q a q') :=
  inferInstanceAs (Decidable (q = false ∧ q' = true))

example : noAcceptCycleNBA.decideNonempty = false := by decide

example : ¬ (language noAcceptCycleNBA).toSet.Nonempty := by
  intro h
  have hd := (NA.Buchi.decideNonempty_eq_true_iff noAcceptCycleNBA).mpr h
  exact Bool.false_ne_true ((by decide : noAcceptCycleNBA.decideNonempty = false).symm.trans hd)

private def emptyStateNBA : NA.Buchi Empty Bool where
  Tr _ _ _ := False
  start := ∅
  accept := ∅

private instance : DecidablePred (· ∈ emptyStateNBA.start) := fun _ => isFalse id
private instance : DecidablePred (· ∈ emptyStateNBA.accept) := fun _ => isFalse id
private instance (q : Empty) (a : Bool) (q' : Empty) : Decidable (emptyStateNBA.Tr q a q') :=
  q.elim

example : emptyStateNBA.decideNonempty = false := by decide

private def emptySymbolNBA : NA.Buchi Unit Empty where
  Tr _ _ _ := True
  start := Set.univ
  accept := Set.univ

private instance : DecidablePred (· ∈ emptySymbolNBA.start) := fun _ => isTrue trivial
private instance : DecidablePred (· ∈ emptySymbolNBA.accept) := fun _ => isTrue trivial
private instance (q : Unit) (a : Empty) (q' : Unit) : Decidable (emptySymbolNBA.Tr q a q') :=
  a.elim

example : emptySymbolNBA.decideNonempty = false := by decide

/-! ### Computable `NA.GenBuchi.toBuchi` forwarding (`k = 2` and `k = 0`) -/

private def alternatingGBA : NA.GenBuchi Bool (Fin 2) Bool where
  Tr q a q' := q' = a ∧ q' ≠ q
  start := {q | q = false}
  accept
    | ⟨0, _⟩ => {q | q = false}
    | ⟨1, _⟩ => {q | q = true}

private instance : DecidablePred (· ∈ alternatingGBA.start) := fun q =>
  inferInstanceAs (Decidable (q = false))

private instance (q a q' : Bool) : Decidable (alternatingGBA.Tr q a q') :=
  inferInstanceAs (Decidable (q' = a ∧ q' ≠ q))

private instance (i : Fin 2) : DecidablePred (· ∈ alternatingGBA.accept i) :=
  match i with
  | ⟨0, _⟩ => fun q => inferInstanceAs (Decidable (q = false))
  | ⟨1, _⟩ => fun q => inferInstanceAs (Decidable (q = true))

example : alternatingGBA.toBuchi.decideNonempty = true := by decide

private def unsatisfiableGBA : NA.GenBuchi Bool (Fin 2) Bool where
  Tr _ _ q' := q' = false
  start := {q | q = false}
  accept
    | ⟨0, _⟩ => {q | q = false}
    | ⟨1, _⟩ => {q | q = true}

private instance : DecidablePred (· ∈ unsatisfiableGBA.start) := fun q =>
  inferInstanceAs (Decidable (q = false))

private instance (q a q' : Bool) : Decidable (unsatisfiableGBA.Tr q a q') :=
  inferInstanceAs (Decidable (q' = false))

private instance (i : Fin 2) : DecidablePred (· ∈ unsatisfiableGBA.accept i) :=
  match i with
  | ⟨0, _⟩ => fun q => inferInstanceAs (Decidable (q = false))
  | ⟨1, _⟩ => fun q => inferInstanceAs (Decidable (q = true))

example : unsatisfiableGBA.toBuchi.decideNonempty = false := by decide

private def zeroCondGBA : NA.GenBuchi Unit (Fin 0) Bool where
  Tr _ _ _ := True
  start := Set.univ
  accept i := i.elim0

private instance : DecidablePred (· ∈ zeroCondGBA.start) := fun _ => isTrue trivial
private instance (q : Unit) (a : Bool) (q' : Unit) : Decidable (zeroCondGBA.Tr q a q') :=
  isTrue trivial
private instance (i : Fin 0) : DecidablePred (· ∈ zeroCondGBA.accept i) := i.elim0

example : zeroCondGBA.toBuchi.decideNonempty = true := by decide

/-! ### Non-vacuous witnesses for bounded lasso, co-Büchi, and hierarchy equivalences -/

example :
    ∃ (u v : List Bool) (hv : v ≠ []),
      u.length < Fintype.card Bool ∧ v.length ≤ Fintype.card Bool ∧
      u ++ω ωSequence.cycle v hv ∈ language eventuallyAllTrueNBA :=
  (NA.Buchi.nonempty_iff_bounded_lasso eventuallyAllTrueNBA).mp
    ((NA.Buchi.decideNonempty_eq_true_iff eventuallyAllTrueNBA).mp (by decide))

private def eventuallyTrueCoBuchi : NA.CoBuchi Bool Bool where
  Tr _ a q' := q' = a
  start := {q | q = false}
  safe := {q | q = true}

example :
    ωSequence.const true ∈ language eventuallyTrueCoBuchi.toBuchi := by
  rw [NA.CoBuchi.toBuchi_language_eq]
  refine ⟨⟨fun k => if k = 0 then false else true⟩, ⟨rfl, fun k => ?_⟩,
    eventually_atTop.mpr ⟨1, fun k hk => ?_⟩⟩
  · simp only [eventuallyTrueCoBuchi, ωSequence.get_fun, ωSequence.get_const,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  · have hk0 : k ≠ 0 := by omega
    simp only [eventuallyTrueCoBuchi, ωSequence.get_fun, hk0, ↓reduceIte, Set.mem_ofPred_eq]

example :
    language eventuallyTrueCoBuchi ≠ ⟨{xs : ωSequence Bool | ∃ᶠ k in atTop, xs k = true}⟩ :=
  coBuchi_strict_separation.2 Bool eventuallyTrueCoBuchi

/-- Concrete non-vacuous witnesses instantiating every `IsRegular.iff_na_*` equivalence on
`Example.eventuallyZero`. -/
theorem eventuallyZero_hierarchy_witnesses :
    (∃ (State : Type) (_ : Finite State) (k : ℕ) (G : NA.GenBuchi State (Fin k) (Fin 2)),
      language G = Example.eventuallyZero) ∧
    (∃ (State : Type) (_ : Finite State) (P : NA.Parity State (Fin 2)),
      language P = Example.eventuallyZero) ∧
    (∃ (State : Type) (_ : Finite State) (R : NA.Rabin State (Fin 2)),
      language R = Example.eventuallyZero) ∧
    (∃ (State : Type) (_ : Finite State) (S : NA.Streett State (Fin 2)),
      language S = Example.eventuallyZero) ∧
    (∃ (State : Type) (_ : Finite State) (M : NA.Muller State (Fin 2)),
      language M = Example.eventuallyZero) := by
  have hreg : Example.eventuallyZero.IsRegular :=
    ⟨Fin 2, inferInstance, Example.eventuallyZeroNa, Example.eventuallyZero_accepted_by_na_buchi⟩
  exact ⟨IsRegular.iff_na_genBuchi.mp hreg, IsRegular.iff_na_parity.mp hreg,
    IsRegular.iff_na_rabin.mp hreg, IsRegular.iff_na_streett.mp hreg,
    IsRegular.iff_na_muller.mp hreg⟩

end CslibFrontierTests.Computability.Automata.NA.OmegaHierarchy
