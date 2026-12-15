/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.Immune
import CslibFrontier.Computability.Kolmogorov.Incompleteness

/-! Negative boundaries for `MinorizesPartrec` and immunity on the literal description method. -/

namespace CslibFrontierTests.KolmogorovIncompleteness

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Complexity Encodable

-- The literal method does not minorize partial recursive decoders: `p ↦ p ++ p` doubles lengths.
example : ¬ literal.MinorizesPartrec := fun h => by
  obtain ⟨c, hc⟩ := h (fun p => Part.some (p ++ p))
    (Computable.list_append.comp Computable.id Computable.id).partrec
  have := hc (List.replicate (c + 1) true) _ (Part.mem_some _)
  simp only [ecomplexity_literal, List.length_append, List.length_replicate] at this
  norm_cast at this
  omega

-- Immunity fails for `literal`: every string is incompressible, and `Set.univ` is an infinite r.e.
-- set.
example : ¬ IsImmune {B | REPred (· ∈ B)}
    {x : List Bool | (x.length : ℕ∞) ≤ literal.ecomplexity x} := fun ⟨_, h⟩ =>
  Set.infinite_univ (h Set.univ (ComputablePred.to_re ⟨fun _ => isTrue trivial,
    (Computable.const true).of_eq fun _ => rfl⟩ |>.of_eq fun _ => by simp) (fun x _ => by simp))

-- Boundary behavior of `complexity` vs `ecomplexity`: an empty method sends every object to `⊤`
-- in `ℕ∞` and to `0` in `ℕ`, whereas under `literal` both equal the string length.
example :
    let emptyMethod : DescriptionMethod ℕ := ⟨fun _ => Computation.empty ℕ⟩
    emptyMethod.ecomplexity 0 = ⊤ ∧ emptyMethod.complexity 0 = 0 ∧
      literal.complexity [true, false] = 2 ∧
      (1 : ℕ∞) ≤ literal.etimeBoundedComplexity 2 [true, false] := by
  intro emptyMethod
  have htop : emptyMethod.ecomplexity 0 = ⊤ :=
    ecomplexity_eq_top_iff.mpr fun _ hp => Computation.notMem_empty 0 hp
  refine ⟨htop, complexity_eq_zero_of_ecomplexity_eq_top htop, by simp, ?_⟩
  exact le_etimeBoundedComplexity_iff.mpr fun p hp => by
    have hpx := (mem_literal_runFor.mp hp).2
    subst hpx
    simp

end CslibFrontierTests.KolmogorovIncompleteness
