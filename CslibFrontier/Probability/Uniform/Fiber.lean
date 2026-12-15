/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Group.Subgroup.Ker
import CslibFrontier.Tactic.UniformRelabel

/-!
# Uniform sampling of a homomorphism fiber

Let `f : G →+ H` be a homomorphism of finite groups, written additively, and let
`s : H → G` be any right inverse. Shifting the equation `f x = y` by a uniform
`r : G`, applying `s` to `y - f r`, and shifting back produces a uniform point
of the fiber over `y`. This point is independent of the shifted target supplied
to the section. Neither commutativity nor additivity of the section is required.

The joint law represents a uniform fiber point as `x₀ + k`, where `f x₀ = y`
and `k` is uniform in the kernel. The argument is a bijective change of variables.

## Main results

* `Cslib.Probability.PMF.uniformOfFintype_map_shifted_section`: exact joint law of the
  shifted target and solution for an arbitrary section of a finite-group homomorphism.
* `Cslib.Probability.PMF.uniformOfFintype_map_shifted_section_snd`: marginal uniformity on the
  fiber `{g : G // f g = y}` for an arbitrary section.
* `Cslib.Probability.PMF.uniformOfFintype_map_shifted_section_restrict`: partial-target affine-fiber
  uniformity on `{g : G // ∀ i ∈ Q, f g i = vals i}` when coordinates on `Q : Finset ι` are fixed
  and coordinates outside `Q` are uniform.
-/

public section

namespace Cslib.Probability.PMF

section JointLaw

variable {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]

open Classical in
/-- A uniform shift makes the solution uniform in the target fiber and independent of the
shifted target. The right inverse `s` need not be additive. The point `x₀` can be any
solution, so the right-hand side does not depend on the section. -/
theorem uniformOfFintype_map_shifted_section (f : G →+ H) (s : H → G)
    (hs : Function.RightInverse s f) (y : H) (x₀ : G) (hx₀ : f x₀ = y) :
    (uniformOfFintype G).map (fun r => (y - f r, s (y - f r) + r)) =
      (uniformOfFintype H).bind fun z =>
        (uniformOfFintype f.ker).map fun k => (z, x₀ + k.val) := by
  let e : G ≃ H × f.ker :=
    { toFun := fun r =>
        (y - f r, ⟨-x₀ + (s (y - f r) + r), by
          change f (-x₀ + (s (y - f r) + r)) = 0
          rw [map_add, map_neg, map_add, hs, hx₀, sub_add_cancel, neg_add_cancel]⟩)
      invFun := fun p => -s p.1 + (x₀ + p.2.val)
      left_inv := by
        intro r
        dsimp
        simp only [add_neg_cancel_left, neg_add_cancel_left]
      right_inv := by
        rintro ⟨z, k⟩
        have hk : f k.val = 0 := k.property
        have ht : y - f (-s z + (x₀ + k.val)) = z := by
          apply sub_eq_iff_eq_add.mpr
          rw [map_add, map_neg, map_add, hs, hx₀, hk, add_zero, add_neg_cancel_left]
        apply Prod.ext
        · exact ht
        · apply Subtype.ext
          change -x₀ + (s (y - f (-s z + (x₀ + k.val))) +
            (-s z + (x₀ + k.val))) = k.val
          rw [ht]
          simp only [add_neg_cancel_left, neg_add_cancel_left] }
  relabel_uniform e with r
  apply Prod.ext
  · rfl
  · change s (y - f r) + r = x₀ + (-x₀ + (s (y - f r) + r))
    simp only [add_neg_cancel_left]

end JointLaw

open Classical in
/-- Second marginal of `uniformOfFintype_map_shifted_section`: for any right inverse `s` of a
finite-group homomorphism `f` and any particular solution `x₀` of `f x₀ = y`, shifting by a
uniform `r : G` produces a uniform point `x₀ + k` of the affine fiber over `y`. -/
theorem uniformOfFintype_map_shifted_section_snd {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] (f : G →+ H) (s : H → G)
    (hs : Function.RightInverse s f) (y : H) (x₀ : G) (hx₀ : f x₀ = y) :
    (uniformOfFintype G).map (fun r => s (y - f r) + r) =
      (uniformOfFintype f.ker).map fun k => x₀ + k.val := by
  have : Finite H := Finite.of_surjective f hs.surjective
  have : Fintype H := Fintype.ofFinite H
  have h := congrArg (PMF.map Prod.snd) (uniformOfFintype_map_shifted_section f s hs y x₀ hx₀)
  simpa only [PMF.map_comp, PMF.map_bind, Function.comp_def, PMF.bind_const] using h

open Classical in
/-- **Partial-target fiber uniformity**: let `f : G →+ (ι → R)` be a homomorphism of finite
additive groups with any right inverse `s` (not required to be additive), and fix target values
`vals` on `Q : Finset ι`. Drawing the off-`Q` target coordinates `u` uniformly alongside an
independent uniform shift `r : G` produces a uniform point of the affine fiber
`{g : G // ∀ i ∈ Q, f g i = vals i}`. -/
theorem uniformOfFintype_map_shifted_section_restrict {G ι R : Type*}
    [AddGroup G] [AddGroup R] [Fintype G] [Fintype ι] [DecidableEq ι] [Fintype R]
    (f : G →+ (ι → R)) (s : (ι → R) → G) (hs : Function.RightInverse s f)
    (Q : Finset ι) (vals : ι → R) :
    ((uniformOfFintype ((j : {j // j ∉ Q}) → R)).bind fun u =>
        (uniformOfFintype G).map fun r =>
          s ((fun i => if h : i ∈ Q then vals i else u ⟨i, h⟩) - f r) + r) =
      (@uniformOfFintype {g : G // ∀ i ∈ Q, f g i = vals i} _
        ⟨⟨s vals, fun i _ => congrFun (hs vals) i⟩⟩).map Subtype.val := by
  classical
  let combine : ((j : {j // j ∉ Q}) → R) → (ι → R) :=
    fun u i => if h : i ∈ Q then vals i else u ⟨i, h⟩
  have hinner : ∀ u : (j : {j // j ∉ Q}) → R,
      (uniformOfFintype G).map (fun r => s (combine u - f r) + r) =
        (uniformOfFintype f.ker).map fun k => s (combine u) + k.val := fun u => by
    convert uniformOfFintype_map_shifted_section_snd f s hs (combine u) (s (combine u))
      (hs (combine u))
  change ((uniformOfFintype ((j : {j // j ∉ Q}) → R)).bind fun u =>
      (uniformOfFintype G).map fun r => s (combine u - f r) + r) = _
  simp_rw [hinner]
  rw [PMF.uniformOfFintype_bind_map]
  have hfs : ∀ v, f (s v) = v := hs
  let e : (((j : {j // j ∉ Q}) → R) × f.ker) ≃ {g : G // ∀ i ∈ Q, f g i = vals i} :=
    { toFun := fun (u, k) =>
        ⟨s (combine u) + k.val, fun i hi => by
          have hk : f k.val i = 0 := congrFun k.property i
          simp only [map_add, Pi.add_apply, hfs, combine, hi, ↓reduceDIte, hk, add_zero]⟩
      invFun := fun g =>
        let u : (j : {j // j ∉ Q}) → R := fun j => f g.val j.val
        (u, ⟨-s (combine u) + g.val, by
          ext i
          change f (-s (combine u) + g.val) i = 0
          by_cases hi : i ∈ Q
          · simp only [map_add, map_neg, Pi.add_apply, Pi.neg_apply, hfs, combine, hi, ↓reduceDIte,
              g.property i hi, neg_add_cancel]
          · simp only [map_add, map_neg, Pi.add_apply, Pi.neg_apply, hfs, combine, hi, ↓reduceDIte,
              u, neg_add_cancel]⟩)
      left_inv := by
        rintro ⟨u, k⟩
        have hu : (fun j : {j // j ∉ Q} => f (s (combine u) + k.val) j.val) = u := by
          funext ⟨j, hj⟩
          have hk : f k.val j = 0 := congrFun k.property j
          simp only [map_add, Pi.add_apply, hfs, combine, hj, ↓reduceDIte, hk, add_zero]
        refine Prod.ext hu (Subtype.ext ?_)
        dsimp only
        rw [hu]
        simp only [neg_add_cancel_left]
      right_inv := by
        intro g
        apply Subtype.ext
        dsimp only
        simp only [add_neg_cancel_left] }
  have : Nonempty {g : G // ∀ i ∈ Q, f g i = vals i} :=
    ⟨⟨s vals, fun i _ => congrFun (hs vals) i⟩⟩
  relabel_uniform e with p

end Cslib.Probability.PMF
