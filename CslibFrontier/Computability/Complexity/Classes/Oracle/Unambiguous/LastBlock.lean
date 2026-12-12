/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.PH

/-!
# The last block of an alternating test

`Cslib.Complexity.PasswordOracle.alternation_snoc` separates the final quantified block.
The existential search in the resulting predicate looks for a witness when the final
quantifier is existential and a counterexample when it is universal.
-/

public section

namespace Cslib.Complexity.PasswordOracle

/-- Polarity of the next quantifier after a prefix of `k` blocks starting with `q`. -/
@[expose] def lastGate (q : Bool) : ℕ → Bool
  | 0 => q
  | k + 1 => !(lastGate q k)

@[simp] theorem lastGate_zero (q : Bool) : lastGate q 0 = q := rfl

@[simp] theorem lastGate_succ (q : Bool) (k : ℕ) :
    lastGate q (k + 1) = !(lastGate q k) := rfl

private theorem lastGate_flip (q : Bool) (k : ℕ) : lastGate (!q) k = !(lastGate q k) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [lastGate_succ, ih]

/-- Separate the last block as an existential test with its input and output negated
exactly when the last quantifier is universal. -/
theorem alternation_snoc {q : Bool} (ns : List ℕ) (c : ℕ) (P : List Bool → Prop) :
    Alternation q (ns ++ [c]) P ↔ Alternation q ns (fun w =>
      ((∃ z : List Bool, z.length = c ∧ (P (w ++ z) ↔ lastGate q ns.length = true)) ↔
        lastGate q ns.length = true)) := by
  induction ns generalizing q P with
  | nil => cases q <;> simp [alternation_true_cons, alternation_false_cons]
  | cons n ns ih =>
    have step (w : List Bool) := ih (q := !q) (fun v => P (w ++ v))
    simp only [lastGate_flip, ← lastGate_succ, ← List.append_assoc] at step
    cases q
    · exact forall_congr' fun w => imp_congr_right (fun _ => step w)
    · exact exists_congr fun w => and_congr_right (fun _ => step w)

end Cslib.Complexity.PasswordOracle
