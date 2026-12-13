/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.RegularSyndrome
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.Positivity

/-!
# Threshold weight for regular XOR separation

Fix one sumset and a disjoint translate at the quartic lower bound's dimensions. A real
linear combination of short full binary circuits that scores each element above its
translate by at least one must have total absolute weight at least `2^(m-1)`. The components,
their number and their weights may all depend on the instance. Gates can be shared arbitrarily.

The proof averages matched differences over the list choices, retaining multiplicities.
Each component has small discrepancy on both translates relative to the same uniform mean.
This original application gives a necessary condition on decompositions of unrestricted
separators. It does not imply a decomposition of a circuit into smaller ones.

## Main results

* `Cslib.Code.exists_hard_regularXor_threshold` gives the weight bound for every common gap.
-/

public section

namespace Cslib.Code

open Finset Circuits
open scoped BigOperators

private theorem gap_le_weight {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {t : ℕ} (f g : Fin t → X → Y → ℝ) (w : Fin t → ℝ) (δ gap : ℝ)
    (hmean : ∀ i, |(𝔼 x, 𝔼 y, f i x y) - (𝔼 x, 𝔼 y, g i x y)| ≤ δ)
    (hgap : ∀ x y, gap ≤ ∑ i, w i * (f i x y - g i x y)) :
    gap ≤ (∑ i, |w i|) * δ := by
  calc
    gap ≤ 𝔼 x, 𝔼 y, ∑ i, w i * (f i x y - g i x y) :=
      le_expect univ_nonempty fun x _ => le_expect univ_nonempty fun y _ => hgap x y
    _ ≤ _ := by
      simp only [expect_sum_comm, ← mul_expect, expect_sub_distrib, sum_mul]
      refine sum_le_sum fun i _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmean i) (abs_nonneg _)

/-- For one disjoint pair, simultaneous separation of all matched points by a weighted
sum of `4m^4`-gate tests requires exponential total absolute weight per unit gap.
The bits are scored as zero and one. A common threshold with a gap implies the displayed
pairwise condition. Each component may use the full binary basis and shared gates. -/
theorem exists_hard_regularXor_threshold {m : ℕ} (hm : 2 ^ 16 ≤ m) :
    let b := 4096 * m ^ 2
    let n := m * (16 * Nat.log 2 m)
    ∃ (g : Fin m → Fin b → Fin n → Bool) (H : Matrix (Fin n) (Fin m × Fin b) Bool)
      (z : Fin n → Bool),
      (regularXorSums g H).Nonempty ∧
      (∀ u ∈ regularXorSums g H, ∀ v ∈ regularXorSums g H, u ≠ v + z) ∧
      ∀ (t : ℕ) (C : Fin t → Circuit (fullSignature 2 Bool) n 1)
        (w : Fin t → ℝ) (gap : ℝ), (∀ i, (C i).size ≤ 4 * m ^ 4) →
        let value := fun i u => if (C i).eval fullInterpretation u 0 then (1 : ℝ) else 0
        (∀ u ∈ regularXorSums g H, gap ≤ ∑ i, w i * (value i u - value i (u + z))) →
        gap * 2 ^ m ≤ 2 * ∑ i, |w i| := by
  intro b n
  obtain ⟨hn, ht⟩ := regularXor_dimensions hm
  obtain ⟨bad, hdens, good⟩ :=
    exists_small_exceptional_set_regularXor hm hn (b := b) (by unfold b; omega)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨g, H, z, hp, hne, hz⟩ := exists_disjoint_regularXorSums_outside hb ht bad hdens
  refine ⟨g, H, z, hne, hz, ?_⟩
  intro t C w gap hC value hgap
  let A := univ.filter (fun x : Fin m × Fin b → Bool => IsRegularWord x)
  let s₀ : Fin m → Fin b := fun _ => ⟨0, hb⟩
  have : Nonempty A :=
    ⟨regularWord s₀, mem_filter.mpr ⟨mem_univ _, isRegular_regularWord s₀⟩⟩
  have : Nonempty (Fin m → Fin b) := ⟨s₀⟩
  let u := fun (x : A) (s : Fin m → Fin b) => syndrome H x.val + ∑ i, g i (s i)
  let test := fun a i x s => value i (u x s + a)
  have hmean (i) (a) : |(𝔼 x, 𝔼 s, test a i x s) -
      (dens {v | (C i).eval fullInterpretation v 0 = true} : ℝ)| < ((2 : ℝ) ^ m)⁻¹ := by
    simp only [test, value, Fintype.expect_boole]
    exact good _ hp (C i) (hC i) a
  have h := gap_le_weight (test 0) (test z) w (2 * ((2 : ℝ) ^ m)⁻¹) gap
    (fun i => by
      have h := (hmean i z).le
      rw [abs_sub_comm] at h
      rw [two_mul]
      exact (abs_sub_le _ _ _).trans (add_le_add (hmean i 0).le h))
    (fun x s => by
      simpa only [test, add_zero] using
        hgap (u x s) ⟨x.val, (mem_filter.mp x.property).2, s, rfl⟩)
  rwa [← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm _ (2 : ℝ)] at h

end Cslib.Code
