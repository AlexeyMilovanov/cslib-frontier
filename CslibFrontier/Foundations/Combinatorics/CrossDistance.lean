/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Combinatorics.SetFamily.KruskalKatonaAndHarperIsoperimetry

/-!
# Separated families in the Boolean cube

For two families at cross distance at least `d > 0`, Harper's vertex-isoperimetric
inequality bounds the smaller family by the size of a Hamming ball of radius
`⌈(n - d) / 2⌉`. Opposite balls attain the bound when `n - d` is even and `d ≤ n`.

## Main results

* `Cslib.BitString.min_card_le_ballSize_of_hammingDist_ge` is a library-original
  application of `harper_cubeClosedBall_and_hammingBall`.
-/

public section

namespace Cslib.BitString

open Finset Cslib.Combinatorics.KruskalKatonaAndHarper

/-- If every word of `A` is at distance at least `d > 0` from every word of `B` and
`2 * r + d ≥ n`, one of the families has size at most that of a radius-`r` ball. -/
theorem min_card_le_ballSize_of_hammingDist_ge {n d r : ℕ} (A B : Finset (Fin n → Bool))
    (hd : 0 < d) (hr : n ≤ 2 * r + d) (h : ∀ x ∈ A, ∀ y ∈ B, d ≤ hammingDist x y) :
    min #A #B ≤ ballSize n r := by
  rcases le_total #A (ballSize n r) with hA | hA
  · exact (min_le_left _ _).trans hA
  -- Harper bounds the size of the neighborhood of A, which is disjoint from B.
  obtain ⟨-, -, -, -, harper⟩ := harper_cubeClosedBall_and_hammingBall n (d - 1) r
  have hsmall : ballSize n (min n r) ≤ #A := by
    refine le_trans ?_ hA
    rw [← card_filter_weight_le_eq_ballSize, ← card_filter_weight_le_eq_ballSize]
    exact card_le_card (monotone_filter_right _ fun _ _ hx => (le_min_iff.mp hx).2)
  have hB : B ⊆ (cubeClosedBall (d - 1) A)ᶜ := by
    intro y hy
    refine mem_compl.mpr fun hb => ?_
    obtain ⟨x, hx, hxy⟩ := (mem_filter.mp hb).2
    exact (Nat.sub_lt hd (by decide : 0 < 1)).not_ge ((h x hx y hy).trans hxy)
  let D : Finset (Fin n → Bool) := {x | weight x ≤ min n (r + (d - 1))}
  calc
    min #A #B ≤ #(cubeClosedBall (d - 1) A)ᶜ := (min_le_right _ _).trans (card_le_card hB)
    _ ≤ #Dᶜ := by
      rw [card_compl, card_compl]
      apply Nat.sub_le_sub_left
      dsimp only [D]
      rw [card_filter_weight_le_eq_ballSize]
      exact harper A hsmall
    _ ≤ ballSize n r := by
      -- Complement every bit outside the larger ball to land in the radius-r ball.
      rw [← card_filter_weight_le_eq_ballSize]
      refine card_le_card_of_injOn (fun x i => !x i) ?_ ?_
      · intro x hx
        have hw := weight_le_length x
        have hout : ¬weight x ≤ min n (r + (d - 1)) :=
          fun he => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _, he⟩)
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [weight_not, Fintype.card_fin]
        omega
      · exact fun _ _ _ _ he => funext fun i => Bool.not_inj (congrFun he i)

end Cslib.BitString
