/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.Dyadic
import CslibFrontier.Computability.Probabilistic.Finite
import CslibFrontier.Computability.Probabilistic.Sampling.BitString

/-!
# Exact sampling from fixed dyadic programs

`isPPTOn_fixedDyadicDraw` samples a power-of-two range by drawing a fixed-width bit string.
`isPPTOn_fixedDyadic` extends this to a fixed tree with dyadic private draws on every path.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- A fixed uniform draw of dyadic size has a bounded fair-bit implementation. -/
theorem isPPTOn_fixedDyadicDraw {A : Type} (input : A ↪ List Bool)
    (n : ℕ) (hn : IsDyadicDraw n) :
    IsPPTOn input (encFinite (Fin (n + 1))) (fun _ => ProbComp.unifFin n) := by
  obtain ⟨b, hb⟩ := hn
  have hbits : IsPPTOn input (encBitString b) (fun _ => ProbComp.uniform (BitString b)) :=
    isPPTOn_iff_encoded.mpr (const (encIn := input) b).uniformBitString
  let e : BitString b ≃ Fin (n + 1) :=
    Fintype.equivFinOfCardEq (by simp [BitString, hb])
  apply (hbits.map (of_finite e)).congr
  intro x
  rw [ProbComp.eval_map, ProbComp.eval_uniform, ProbComp.eval_unifFin,
    PMF.uniformOfFintype_map_equiv]

-- A singleton draw requires zero fair bits. A three-way draw is outside the hypothesis.
private example : IsDyadicDraw 0 ∧ ¬ IsDyadicDraw 2 := by
  refine ⟨isDyadicDraw_zero, ?_⟩
  rintro ⟨_ | _ | b, h⟩
  · contradiction
  · contradiction
  · have h4 : 2 ^ 2 ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- A fixed program assembled from dyadic draws admits a bounded fair-bit implementation. -/
theorem isPPTOn_fixedDyadic {A B : Type} (input : A ↪ List Bool) (output : B ↪ List Bool)
    (prog : ProbComp B) (h : OracleComp.QueriesSatisfy IsDyadicDraw prog) :
    IsPPTOn input output (fun _ => prog) := by
  induction prog using OracleComp.induction generalizing A with
  | pure x => exact (const x).isPPTOn
  | query_bind n ks ih =>
    obtain ⟨hn, hs⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h
    have hnext := IsPPTOn.finite_cases
      (branch := fun b (_ : Fin (n + 1)) => ks b)
      (id' (encIn := encFinite (Fin (n + 1)))) (fun b => ih b _ (hs b))
    simpa only [ProbComp.unifFin, PFunctor.FreeM.bind_eq_bind] using
      (isPPTOn_fixedDyadicDraw input n hn).bind (second := ks) hnext

end Cslib.Probability
