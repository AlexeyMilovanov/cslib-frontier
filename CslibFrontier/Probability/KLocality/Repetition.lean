/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Probability.KLocality
public import Mathlib.Combinatorics.HalesJewett
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Probability.KLocality.Exposure

/-!
# Unbounded cost under repetition of a support

Fix an order `k` and a nonempty Boolean support `S`. If the uniform law on `S`
is local, so is the uniform law on each Cartesian power. Otherwise the cost
of **every** law with support the full Cartesian power tends to infinity.

Color each supported word by one possible hidden extension. On a monochromatic
combinatorial line the hidden bits are constant. Copying one input into all
variable positions of the line and fixing the remaining positions preserves
polynomial degree. The resulting energy exposes the original support. Thus
a nonlocal uniform law forces a coloring free of monochromatic lines.

## Main results

* `isKLocal_uniform_power` gives the zero-cost case.
* `exists_coloring_of_localizationComplexity_le` reduces hidden-bit bounds to
  colorings with no monochromatic line.
* `eventually_lt_localizationComplexity_power` applies the Hales-Jewett theorem.
  The threshold may depend on the support and the budget. No linear rate is asserted.

We use the support characterization of [Schlesinger and Grochow][SchlesingerGrochow2026].
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF Combinatorics

variable {ι J : Type*} [Finite ι] [Finite J] {k : ℕ}
  {S : Finset (ι → Bool)} {hs : S.Nonempty}

/-- A local uniform law stays local on every Cartesian power, including the empty power. -/
theorem isKLocal_uniform_power (h : IsKLocal k (uniformOfFinset S hs))
    (A : Finset (J × ι → Bool)) (hA : A.Nonempty)
    (ha : ∀ x, x ∈ A ↔ ∀ j, (fun i => x (j, i)) ∈ S) :
    IsKLocal k (uniformOfFinset A hA) := by
  let block (j : J) (x : J × ι → Bool) (i : ι) := x (j, i)
  have he : (A : Set (J × ι → Bool)) = ⋂ j, block j ⁻¹' (S : Set (ι → Bool)) := by
    ext x
    rw [Set.mem_iInter]
    exact ha x
  rw [isKLocal_uniformOfFinset_iff hA, he]
  apply hasSupportEnergy_iInter
  intro j
  rw [← Nat.mul_one k]
  exact ((isKLocal_uniformOfFinset_iff hs).mp h).preimage (block j)
    fun i => bitVal_mem_lowDegree (j, i)

private theorem local_of_supported_line {l : ℕ} {q : PMF (((J × ι) ⊕ Fin l) → Bool)}
    (hq : IsKLocal k q)
    (hout : ∀ x ∈ q.support, ∀ j, (fun i => x (.inl (j, i))) ∈ S)
    (L : Line (↥S) J) (y : BitString l)
    (hin : ∀ a, Sum.elim (fun ji : J × ι => (L a ji.1).val ji.2) y ∈ q.support) :
    IsKLocal k (uniformOfFinset S hs) := by
  let D := L.map Subtype.val
  let φ (x : ι → Bool) := Sum.elim (fun ji : J × ι => D x ji.1 ji.2) y
  have he : (S : Set (ι → Bool)) = φ ⁻¹' q.support := by
    ext x
    constructor
    · intro hx
      have hD : D x = Subtype.val ∘ L ⟨x, hx⟩ := L.map_apply Subtype.val ⟨x, hx⟩
      change φ x ∈ q.support
      unfold φ
      rw [hD]
      exact hin _
    intro hx
    obtain ⟨j, hj⟩ := D.proper
    change x ∈ S
    simpa only [φ, Sum.elim_inl, D.apply_none x j hj] using hout (φ x) hx j
  obtain ⟨E, hd, hn, hz, _⟩ := hq.exists_support_energy
  have h : HasSupportEnergy k q.support := ⟨E, hd, hn, hz⟩
  rw [isKLocal_uniformOfFinset_iff hs, he, ← Nat.mul_one k]
  refine h.preimage φ ?_
  rintro (⟨j, i⟩ | i)
  · cases hj : D.idxFun j with
    | none =>
      simpa only [φ, Sum.elim_inl, D.apply_none _ _ hj] using bitVal_mem_lowDegree (R := ℝ) i
    | some a =>
      simpa only [φ, Sum.elim_inl, Line.apply_some hj] using
        const_mem_lowDegree (ι := ι) 1 (bitVal ℝ (a i))
  exact const_mem_lowDegree 1 (bitVal ℝ (y i))

/-- The hidden strings color the supported words. Even when there are multiple possible
extensions of each word, choosing any one gives a coloring with no monochromatic line. -/
theorem exists_coloring_of_localizationComplexity_le {m : ℕ}
    (h : ¬IsKLocal k (uniformOfFinset S hs)) {p : PMF (J × ι → Bool)}
    (hp : ∀ x, x ∈ p.support ↔ ∀ j, (fun i => x (j, i)) ∈ S)
    (hm : localizationComplexity k p ≤ m) :
    ∃ C : (J → ↥S) → BitString m, ∀ L : Line (↥S) J, ¬L.IsMono C := by
  classical
  obtain ⟨l, hl, q, hq, rfl⟩ := localizationComplexity_le_iff.mp hm
  rw [PMF.support_map] at hp
  have extend (v : J → ↥S) : ∃ x ∈ q.support,
      x ∘ Sum.inl = fun ji : J × ι => (v ji.1).val ji.2 :=
    (hp _).mpr fun j => (v j).property
  choose F hF eF using extend
  obtain ⟨e⟩ : Nonempty (BitString l ↪ BitString m) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) hl)
  refine ⟨fun v => e (F v ∘ Sum.inr), ?_⟩
  rintro L ⟨c, hc⟩
  let a : ↥S := ⟨hs.choose, hs.choose_spec⟩
  apply h
  refine local_of_supported_line hq (fun x hx => (hp _).mp ⟨x, hx, rfl⟩) L (F (L a) ∘ Sum.inr) ?_
  intro b
  have eq : F (L b) ∘ Sum.inr = F (L a) ∘ Sum.inr :=
    e.injective ((hc b).trans (hc a).symm)
  rw [← eF, ← eq, Sum.elim_comp_inl_inr]
  exact hF (L b)

/-- **Unbounded direct product.** If the uniform law on a support fails order-`k`
locality, then for every fixed budget all sufficiently large powers of the support
require more than that budget. The threshold is uniform over all choices of masses. -/
theorem eventually_lt_localizationComplexity_power
    (h : ¬IsKLocal k (uniformOfFinset S hs)) (m : ℕ) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ p : PMF (Fin r × ι → Bool),
      (∀ x, x ∈ p.support ↔ ∀ j, (fun i => x (j, i)) ∈ S) →
      (m : ℕ∞) < localizationComplexity k p := by
  classical
  obtain ⟨I, inst, hI⟩ := Line.exists_mono_in_high_dimension (↥S) (BitString m)
  refine ⟨Fintype.card I, fun r hr p hp => lt_of_not_ge fun hm => ?_⟩
  obtain ⟨C, hC⟩ := exists_coloring_of_localizationComplexity_le h hp hm
  obtain ⟨e⟩ : Nonempty (I ↪ Fin r) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  obtain ⟨L₀, _⟩ := hI (fun _ _ => false)
  have : Nonempty I := ⟨L₀.proper.choose⟩
  let g : Fin r → I := Function.invFun e
  obtain ⟨L, c, hc⟩ := hI (fun v => C (v ∘ g))
  apply hC ⟨L.idxFun ∘ g, ?_⟩
  · exact ⟨c, hc⟩
  obtain ⟨i, hi⟩ := L.proper
  exact ⟨e i, by simp only [Function.comp_apply, g, Function.leftInverse_invFun e.injective i, hi]⟩

end Cslib.BitString
