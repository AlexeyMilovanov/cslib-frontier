/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Ops
public import CslibFrontier.Foundations.Order.TwoChains

/-!
# Staircase sums and the dimension valuation

`stairExpr` combines pairs of subspace expressions by summing their intersections.
The evaluation identity `eval_stairExpr` computes this expression as `Cslib.Order.stair`
on the underlying subspaces, without assuming either sequence is a chain.

## Main results

For a decreasing family and two increasing families with pointwise comparable values,
`DimCalculus.dim_stairExpr_add` gives the valuation identity. The pointwise sum
calculation needs only comparability.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 9.3][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.SubspaceExpr

variable {K : Type*} {J : Type*} [Field K] {e : Type} [Fintype e]

open PPExpr

/-- The staircase expression `∑_{a < n} F a ∩ g a`. -/
@[expose] def stairExpr (F g : ℕ → PPExpr K J e) : ℕ → PPExpr K J e
  | 0 => PPExpr.zero e
  | n + 1 => ((F 0).inf (g 0)).add (stairExpr (fun a => F (a + 1)) (fun a => g (a + 1)) n)

variable {M : Type*} [AddCommGroup M] [Module K M]

theorem eval_stairExpr (S : J → Submodule K M) :
    ∀ (F g : ℕ → PPExpr K J e) (n : ℕ),
      (stairExpr F g n).eval S = Cslib.Order.stair (fun a => (F a).eval S) (fun a => (g a).eval S) n
  | _, _, 0 => by simp [stairExpr, Cslib.Order.stair, eval_zero]
  | F, g, n + 1 => by
    rw [stairExpr, eval_add, eval_inf, eval_stairExpr S _ _ n, Cslib.Order.stair_succ]

variable {F g h : ℕ → PPExpr K J e} {n : ℕ}

/-- Addition of staircases is pointwise when the two values are comparable at each index. -/
theorem eval_stairExpr_add (S : J → Submodule K M)
    (hc : ∀ i, (g i).eval S ≤ (h i).eval S ∨ (h i).eval S ≤ (g i).eval S) :
    ((stairExpr F g n).add (stairExpr F h n)).eval S =
      (stairExpr F (fun i => (g i).add (h i)) n).eval S := by
  simp only [eval_add, eval_stairExpr]
  exact Cslib.Order.stair_sup_stair n _ _ _ hc

/-- Intersection of staircases is pointwise under the two-chain hypotheses. -/
theorem eval_stairExpr_inf (S : J → Submodule K M)
    (hF : Antitone fun i => (F i).eval S)
    (hg : Monotone fun i => (g i).eval S) (hh : Monotone fun i => (h i).eval S)
    (hc : ∀ i, (g i).eval S ≤ (h i).eval S ∨ (h i).eval S ≤ (g i).eval S) :
    ((stairExpr F g n).inf (stairExpr F h n)).eval S =
      (stairExpr F (fun i => (g i).inf (h i)) n).eval S := by
  simp only [eval_inf, eval_stairExpr]
  exact Cslib.Order.stair_inf_stair n _ _ _ hF hg hh hc

/-- The dimension of a staircase is a valuation on comparable threshold families. -/
theorem DimCalculus.dim_stairExpr_add (D : DimCalculus K J) (n : ℕ)
    (hF : ∀ i j, i ≤ j → (F j).Le (F i)) (hg : ∀ i j, i ≤ j → (g i).Le (g j))
    (hh : ∀ i j, i ≤ j → (h i).Le (h j)) (hc : ∀ i, (g i).Le (h i) ∨ (h i).Le (g i)) :
    D.dim (stairExpr F g n) + D.dim (stairExpr F h n) =
      D.dim (stairExpr F (fun i => (g i).add (h i)) n) +
        D.dim (stairExpr F (fun i => (g i).inf (h i)) n) := by
  rw [← D.dim_add_add_dim_inf]
  refine congrArg₂ (· + ·) (D.dim_eq_of_eval_eq ?_) (D.dim_eq_of_eval_eq ?_)
  · exact fun N _ _ S => eval_stairExpr_add S fun i =>
      (hc i).imp (fun p => p N S) (fun p => p N S)
  · exact fun N _ _ S => eval_stairExpr_inf S (fun i j hij => hF i j hij N S)
      (fun i j hij => hg i j hij N S) (fun i j hij => hh i j hij N S)
      fun i => (hc i).imp (fun p => p N S) (fun p => p N S)

end Cslib.SubspaceExpr
