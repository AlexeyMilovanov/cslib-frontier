/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.Netlist
import Mathlib.Data.List.GetD

/-!
# Runs of a netlist and the cone of influence

A netlist (`Cslib.Digital.Netlist`) runs over an input sequence `us : ℕ → BitString inputs`: from
the state `x`, the state at cycle `t + 1` is the step from the state at cycle `t` with the inputs
`us t` (`Cslib.Digital.Netlist.run`), and every signal has a value at every cycle
(`Cslib.Digital.Netlist.value`).

**The cone of influence.** The *fan-in* of a signal (`Cslib.Digital.Netlist.fanin`) is the list of
signals its value is computed from within one cycle: none for an input, the input `D` for a
flip-flop's output (its value at the next cycle), and the operands for a gate. A set of signals
is *closed* (`Cslib.Digital.Netlist.isClosed`) when it contains the fan-in of each of its signals.
The values of a closed set at every cycle depend only on its inputs, at every cycle, and on its
flip-flops, at the start (`Cslib.Digital.Netlist.value_eq_of_isClosed`). The backward cone of a
list of target signals (`Cslib.Digital.Netlist.cone`) is computed by a search over fan-ins.

**Secret independence.** `Cslib.Digital.Netlist.secretFree secret targets` checks that the
computed cone contains the targets, is closed, and contains none of the input numbers `secret`:
no path through gates and flip-flops leads from a secret input to a target. It is a `Bool`, so
`decide +kernel` checks it on a concrete netlist. Its soundness theorem
(`Cslib.Digital.Netlist.value_eq_of_secretFree`) says that the targets then have the same value at
every cycle in two runs whose inputs differ only in secret inputs, from states that agree on the
cone's flip-flops: the targets' sequences are a function of the cone's flip-flops at the start
(for a delay block, the seed) and of the non-secret inputs (the generator's or injected bits),
and not of the secret.

The search runs on a fuel of one unit per worklist entry popped: the targets, plus the fan-in of
every flip-flop and every gate, each pushed at most once since each signal enters the cone once.
This bound is not proved, since only the closure check carries the soundness theorem: a search
that ran out of fuel gives a cone that fails the check.

## Main definitions

* `Cslib.Digital.Netlist.run`, `Cslib.Digital.Netlist.value`.
* `Cslib.Digital.Netlist.fanin`, `Cslib.Digital.Netlist.isClosed`, `Cslib.Digital.Netlist.cone`.
* `Cslib.Digital.Netlist.secretFree`.

## Main results

* `Cslib.Digital.Netlist.value_eq_of_isClosed`.
* `Cslib.Digital.Netlist.value_eq_of_secretFree`.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

variable (N : Netlist)

/-- **The run** over the input sequence `us` from the state `x`: the state at each cycle. -/
def run (us : ℕ → BitString N.inputs) (x : BitString N.regs) : ℕ → BitString N.regs
  | 0 => x
  | t + 1 => N.step (us t) (run us x t)

/-- The value of signal `j` at cycle `t` of the run over `us` from `x`. -/
def value (us : ℕ → BitString N.inputs) (x : BitString N.regs) (t j : ℕ) : Bool :=
  (N.signals (us t) (N.run us x t)).getD j false

/-- The run from the step at cycle `0` is the run over the shifted inputs. -/
theorem run_succ' (us : ℕ → BitString N.inputs) (x : BitString N.regs) (t : ℕ) :
    N.run us x (t + 1) = N.run (fun s => us (s + 1)) (N.step (us 0) x) t := by
  induction t with
  | zero => simp [run]
  | succ t ih => rw [run, ih]; rfl

/-- The signals that signal `j` is computed from within one cycle: none for an input, the input
`D` for a flip-flop, the operands for a gate, and none beyond the last signal. -/
def fanin (j : ℕ) : List ℕ :=
  if j < N.inputs then []
  else if j < N.inputs + N.regs then [N.next.getD (j - N.inputs) 0]
  else (N.gates.getD (j - (N.inputs + N.regs)) (.not, [])).2

/-- **Closure**: the list `C` contains the fan-in of each of its signals. -/
def isClosed (C : List ℕ) : Bool := C.all fun j => (N.fanin j).all C.contains

/-- The search for the cone: pop the signals of `todo` in turn, adding each new one to `C` and
its fan-in to `todo`, for at most `fuel` pops. -/
def coneAux : ℕ → List ℕ → List ℕ → List ℕ
  | 0, C, _ => C
  | _ + 1, C, [] => C
  | fuel + 1, C, j :: todo =>
    if C.contains j then coneAux fuel C todo else coneAux fuel (j :: C) (N.fanin j ++ todo)

/-- **The backward cone** of the signals `targets`: every signal from which a path through
gates and flip-flops leads to a target, the targets included. -/
def cone (targets : List ℕ) : List ℕ :=
  N.coneAux (targets.length + N.regs + (N.gates.map fun g => g.2.length).sum) [] targets

/-- **Secret independence by the cone of influence**: the cone of `targets` contains them, is
closed, and contains none of the input numbers `secret`. -/
def secretFree (secret targets : List ℕ) : Bool :=
  let C := N.cone targets
  targets.all C.contains && N.isClosed C && C.all fun j => !secret.contains j

variable {N}

/-- A closed list contains the fan-in of each of its signals. -/
private theorem mem_of_isClosed {C : List ℕ} (hC : N.isClosed C = true) {j w : ℕ} (hj : j ∈ C)
    (hw : w ∈ N.fanin j) : w ∈ C := by
  have := List.all_eq_true.1 (List.all_eq_true.1 hC j hj) w hw
  simpa using this

/-- **One cycle**: on a closed list `C`, the signals depend only on the inputs and flip-flops in
`C`. -/
theorem getD_signals_congr {C : List ℕ} (hC : N.isClosed C = true)
    {u u' : BitString N.inputs} {x x' : BitString N.regs}
    (hu : ∀ i : Fin N.inputs, (i : ℕ) ∈ C → u i = u' i)
    (hx : ∀ i : Fin N.regs, N.inputs + i ∈ C → x i = x' i) :
    ∀ j ∈ C, (N.signals u x).getD j false = (N.signals u' x').getD j false := by
  refine getD_signals_congr_of_closed (· ∈ C) (fun i g hg hi w hw => ?_) hu hx
  refine mem_of_isClosed hC hi ?_
  simp only [fanin, Nat.add_sub_cancel_left, show ¬ N.inputs + N.regs + i < N.inputs by omega,
    show ¬ N.inputs + N.regs + i < N.inputs + N.regs by omega, ↓reduceIte]
  rw [List.getD_eq_getElem?_getD, hg]
  exact hw

/-- **The values of a closed list of signals** depend only on its inputs, at every cycle, and on
its flip-flops, at the start. -/
theorem value_eq_of_isClosed {C : List ℕ} (hC : N.isClosed C = true)
    {us us' : ℕ → BitString N.inputs} {x x' : BitString N.regs}
    (hu : ∀ t (i : Fin N.inputs), (i : ℕ) ∈ C → us t i = us' t i)
    (hx : ∀ i : Fin N.regs, N.inputs + i ∈ C → x i = x' i) (t : ℕ) :
    ∀ j ∈ C, N.value us x t j = N.value us' x' t j := by
  induction t with
  | zero => exact getD_signals_congr hC (hu 0) hx
  | succ t ih =>
    refine getD_signals_congr hC (hu (t + 1)) fun i hi => ?_
    exact ih (N.next.getD i 0) (mem_of_isClosed hC hi (by simp [fanin]))

/-- **Soundness of the cone check**: if `secretFree secret targets`, then in two runs whose
inputs agree except on the secret inputs, from states that agree on the flip-flops of the cone,
every target has the same value at every cycle. -/
theorem value_eq_of_secretFree {secret targets : List ℕ}
    (h : N.secretFree secret targets = true) {us us' : ℕ → BitString N.inputs}
    {x x' : BitString N.regs} (hu : ∀ t (i : Fin N.inputs), (i : ℕ) ∉ secret → us t i = us' t i)
    (hx : ∀ i : Fin N.regs, N.inputs + i ∈ N.cone targets → x i = x' i) (t : ℕ) :
    ∀ j ∈ targets, N.value us x t j = N.value us' x' t j := by
  simp only [secretFree, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨htarget, hC⟩, hsecret⟩ := h
  intro j hj
  refine value_eq_of_isClosed hC (fun t i hi => hu t i ?_) hx t j (htarget j hj)
  simpa using hsecret i hi

end Cslib.Digital.Netlist
