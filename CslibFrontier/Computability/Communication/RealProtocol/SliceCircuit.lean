/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.RealProtocol.MiddleLayer
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
import CslibFrontier.Foundations.Data.BitString.WordOps
import CslibFrontier.Logics.Propositional.Resolution.FusionInterpolation

/-!
# Monotone circuits for two-party slice extensions

The library's Rosenbloom construction [Rosenbloom1997] applies to the concatenation of the
two inputs. The slice predicate recovers both halves before applying the two-party function.
Only the final monotone gate depends on this function.
-/

public section

namespace Cslib.Communication

open BitString Logic.PL.CuttingPlanes

/-- Every two-party slice extension has an integer-valued monotone circuit with
`4 * n - 1` binary gates. For empty inputs a single constant wire suffices. -/
theorem exists_monRealDAG_sliceExtension {n : ℕ} (E : BitString n → BitString n → Bool) :
    ∃ D : MonRealDAG (n + n) ℤ, D.binCount = 4 * n - 1 ∧
      ∀ x y : BitString n, 1 ≤ D.eval (Fin.append x y) ↔ sliceExtension E x y = true := by
  by_cases hn : n = 0
  · subst n
    let z : BitString 0 := fun _ => false
    let v : ℤ := if sliceExtension E z z then 1 else 0
    let D : MonRealDAG (0 + 0) ℤ := ⟨1, by decide, fun _ => .const v⟩
    refine ⟨D, rfl, fun x y => ?_⟩
    rw [MonRealDAG.eval, D.evalWire_const _ _ v rfl, Subsingleton.elim x z, Subsingleton.elim y z]
    unfold v
    cases sliceExtension E z z <;> decide
  let S := fun z : BitString (n + n) => E (fstBits z) (sndBits z)
  refine ⟨rosenbloomSliceDAG (n + n) (by omega) n S, ?_, fun x y => ?_⟩
  · rw [rosenbloomSliceDAG_binCount]
    omega
  rw [rosenbloomSliceDAG_eval, ← weight, weight_append, sliceExtension]
  by_cases h : weight x + weight y = n <;> simp [S, h]

end Cslib.Communication
