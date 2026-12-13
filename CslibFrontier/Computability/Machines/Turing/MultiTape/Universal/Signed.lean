/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.SignedReplay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode

/-!
# The clocked signed machine used by the counting tensor

An input starts with a framed table description and remains readable in full during
simulation. One matching action is deterministic. Two matching action occurrences request
a private bit. A terminal output `[1]` means positive and `[0]` negative. Invalid programs,
invalid outputs and a running branch at timeout contribute zero.

`decode_frame_append` and `run_frame_append` allow a suffix after the framed program.
`run_eq_sum_verifier` sums deterministic replays, and `natAbs_universalCount_le` bounds
the result at the prescribed clock.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 12, the coefficient of a computation][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Turing.MultiTapeTM.Universal.Signed

open Turing.SignedReplay

/-- The fixed work and input alphabet consists of the two bits and the blank. -/
def binarySymbol (v : Option ℕ) : Bool := v.all (· < 2)

/-- Occurrences matching a key, retaining their table order and multiplicity. -/
def actions (d : Desc) (key : Key) : List Act :=
  (d.table.filter fun entry => entry.1 = key).map Prod.snd

/-- The table has the declared arity, uses the binary alphabet and supplies at most two
actions for a transition. -/
def valid (d : Desc) : Bool :=
  d.table.all fun (key, a) =>
    key.work.length == d.tapes && a.workTapes.length == d.tapes &&
    binarySymbol key.input && key.work.all binarySymbol && binarySymbol a.output &&
    a.workTapes.all (fun w => w.1.all binarySymbol) && (actions d key).length ≤ 2

/-- The input prefix must be the canonical framed encoding of a valid description. -/
def decode (w : List Bool) : Option Desc :=
  let d := decodeDesc (undelimit w)
  if delimit (eDesc d) <+: w ∧ valid d then some d else none

/-- The pinned program may be followed by an arbitrary data and advice suffix. -/
theorem decode_frame_append (d : Desc) (suffix : List Bool) (hd : valid d) :
    decode (delimit (eDesc d) ++ suffix) = some d := by
  unfold decode
  rw [decodeDesc_undelimit_delimit_append]
  simp only [List.prefix_append, hd, and_self, ite_true]

/-- The simulation configuration and the output emitted so far. -/
structure State where
  /-- The work tapes and the two kinds of head position. -/
  cfg : SCfg
  /-- Emitted symbols in chronological order. -/
  output : List ℕ

/-- A description starts with blank work tapes and can read the entire input. -/
def initial (d : Desc) : State := ⟨init d, []⟩

/-- Apply one actual transition to the universal machine's work tapes and input head. -/
def advance (x : List ℕ) (s : State) (a : Act) : State :=
  ⟨a.apply x s.cfg, s.output ++ a.output.toList⟩

/-- A terminal word represents a positive, negative or zero branch contribution. -/
def verdict : List ℕ → SignType
  | [1] => .pos
  | [0] => .neg
  | _ => .zero

/-- The next deterministic, private-bit or terminal instruction selected by the table. -/
def move (d : Desc) (x : List ℕ) (s : State) : Move State :=
  match s.cfg.state with
  | none => .halt (verdict s.output)
  | some q =>
    match actions d (s.cfg.key x q) with
    | [a] => .step (advance x s a)
    | [a, b] => .request (advance x s a) (advance x s b)
    | _ => .halt .zero

-- Two identical positive actions count twice. The running state has no contribution at
-- clock zero, and adding a third occurrence makes the description invalid.
example :
    let key : Key := ⟨0, some 1, []⟩
    let action : Act := ⟨.zero, [], some 1, none⟩
    let d : Desc := ⟨0, 0, [(key, action), (key, action)]⟩
    valid d = true ∧ count (move d [1]) 1 (initial d) = 2 ∧
      count (move d [1]) 0 (initial d) = 0 ∧
      valid { d with table := (key, action) :: d.table } = false := by
  decide

/-- The integer signed count of the framed program on its full input at an arbitrary clock. -/
def run (t : ℕ) (w : List Bool) : ℤ :=
  match decode w with
  | none => 0
  | some d => count (move d (w.map eBit)) t (initial d)

/-- Section 12's clocked signed table `U*_n(x)` for the chosen self-delimiting encoding. -/
def universalCount (w : List Bool) : ℤ := run (w.length ^ 100) w

/-- Replay one fixed guess word for the encoded program; invalid descriptions contribute zero. -/
def verifier (t : ℕ) (w : List Bool) (b : Fin t → Bool) : ℤ :=
  match decode w with
  | none => 0
  | some d => replay (move d (w.map eBit)) t (initial d) b

/-- Exact equality between the run and its deterministic padded-guess sum. -/
theorem run_eq_sum_verifier (t : ℕ) (w : List Bool) :
    run t w = ∑ b : Fin t → Bool, verifier t w b := by
  cases h : decode w with
  | none => simp [run, verifier, h]
  | some d =>
    simpa only [run, verifier, h] using
      (sum_replay (move d (w.map eBit)) t t le_rfl (initial d)).symm

/-- The actual signed table has magnitude at most the number of clock-length binary words. -/
theorem natAbs_universalCount_le (w : List Bool) :
    (universalCount w).natAbs ≤ 2 ^ w.length ^ 100 := by
  cases h : decode w with
  | none => simp [universalCount, run, h]
  | some d =>
    simpa only [universalCount, run, h] using
      abs_count_le (move d (w.map eBit)) (w.length ^ 100) (initial d)

/-- For a canonical program prefix the run uses the encoded table and keeps both the prefix
and the suffix on its read-only input tape. -/
theorem run_frame_append (d : Desc) (suffix : List Bool) (hd : valid d) (t : ℕ) :
    run t (delimit (eDesc d) ++ suffix) =
      count (move d ((delimit (eDesc d) ++ suffix).map eBit)) t (initial d) := by
  rw [run, decode_frame_append d suffix hd]

end Turing.MultiTapeTM.Universal.Signed
