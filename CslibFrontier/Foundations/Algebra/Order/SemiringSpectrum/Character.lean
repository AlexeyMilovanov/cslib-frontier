/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.State
public import Mathlib.Basic.NNReal.Defs
import CslibFrontier.Foundations.Algebra.Order.SemiringSpectrum.Multiplicative
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Monotone characters from additive states

Let `S` be a partially ordered commutative semiring in which multiplication by an element is
monotone, every element is nonnegative and below a natural number, and every nonzero element is
at least `1`. If some monotone additive state detects `T` with multiplicity `k`, then so does a
monotone semiring homomorphism `S →+* ℝ≥0`
(`Cslib.SemiringSpectrum.exists_nnreal_character_of_nonempty_stateSet`).

The states form a compact convex set closed under the normalized multiplications
`f ↦ (x ↦ f (z * x) / f z)`, so `Cslib.SemiringSpectrum.exists_mul_of_isCompact_convex` gives a
multiplicative state. The same argument gives characters satisfying linear inequalities that are
stable under multiplication (`Cslib.SemiringSpectrum.exists_character_of_constraints`).

## Main results

* `Cslib.SemiringSpectrum.exists_nnreal_character_of_nonempty_stateSet`.
* `Cslib.SemiringSpectrum.exists_character_of_constraints`.

## References

* [OpenAI2026EuclideanSpectrum], §2.4, proof of Lemma 2.2
-/

public section

namespace Cslib.SemiringSpectrum

open Set
open scoped NNReal

/-- A semiring homomorphism to `ℝ` with nonnegative values, as a homomorphism to `ℝ≥0`. -/
@[expose] def toNNReal {R : Type*} [NonAssocSemiring R] (g : R →+* ℝ) (hg : ∀ x, 0 ≤ g x) :
    R →+* ℝ≥0 where
  toFun x := ⟨g x, hg x⟩
  map_zero' := NNReal.eq g.map_zero
  map_one' := NNReal.eq g.map_one
  map_add' x y := NNReal.eq (g.map_add x y)
  map_mul' x y := NNReal.eq (g.map_mul x y)

variable {S : Type*} [CommSemiring S] [PartialOrder S] [PosMulMono S]

/-- Normalized multiplication by `z` maps states to states when `f z > 0`. -/
private theorem IsState.normalize {T : S} {k : ℕ} {f : S → ℝ} (hf : IsState T k f)
    (hzero : ∀ x : S, 0 ≤ x) {z : S} (hz : 0 < f z) :
    IsState T k fun x => f (z * x) / f z where
  map_zero := by simp [hf.map_zero]
  map_one := by simp [hz.ne']
  map_add x y := by rw [mul_add, hf.map_add, add_div]
  monotone x y h := div_le_div_of_nonneg_right
    (hf.monotone (mul_le_mul_of_nonneg_left h (hzero z))) hz.le
  detect s := by
    rw [mul_left_comm, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hf.detect (z * s)) hz.le

/-- **Characters from states.** In a partially ordered commutative semiring in which
multiplication by an element is monotone, every element is nonnegative and below a natural
number, and every nonzero element is at least `1`: if some monotone additive state detects `T`
with multiplicity `k`, then some monotone semiring homomorphism `χ : S →+* ℝ≥0` has `k ≤ χ T`. -/
theorem exists_nnreal_character_of_nonempty_stateSet (T : S) (k : ℕ) (hzero : ∀ x : S, 0 ≤ x)
    (hunit : ∀ x : S, x ≠ 0 → 1 ≤ x) (hbound : ∀ x : S, ∃ n : ℕ, x ≤ n)
    (hne : (stateSet T k).Nonempty) :
    ∃ χ : S →+* ℝ≥0, Monotone χ ∧ (k : ℝ≥0) ≤ χ T := by
  choose R hR using hbound
  have hone {f : S → ℝ} (hf : IsState T k f) {z : S} (hz : z ≠ 0) : 1 ≤ f z :=
    hf.map_one ▸ hf.monotone (hunit z hz)
  obtain ⟨f, hf, hmul⟩ := exists_mul_of_isCompact_convex (stateSet T k) (fun x => R x) hne
    (isCompact_stateSet T k hzero fun x => ⟨R x, hR x⟩) (convex_stateSet T k)
    (fun f hf => hf.map_zero) (fun f hf => hf.map_one) (fun f hf => hf.mem_Icc hzero hR)
    (fun z hz => ⟨1, one_pos, fun f hf => hone hf hz⟩)
    fun z hz f hf => hf.normalize hzero (one_pos.trans_le (hone hf hz))
  let g : S →+* ℝ := ⟨⟨⟨f, hf.map_one⟩, hmul⟩, hf.map_zero, hf.map_add⟩
  have hg (x : S) : 0 ≤ g x := hf.map_zero ▸ hf.monotone (hzero x)
  refine ⟨toNNReal g hg, fun x y h => hf.monotone h, ?_⟩
  change (k : ℝ) ≤ f T
  simpa [hf.map_one] using hf.detect 1

/-- **Characters with multiplicatively stable constraints.** Let `S` be a partially ordered
commutative semiring with nonnegative elements in which multiplication by an element is monotone.
Consider linear constraints `g (A i * U) ≤ c i * g (B i * U)` for all `U`, indexed by `I`. Suppose
that the constraints indexed by `fixed` bound every element above (`upper`) and every nonzero
element below (`lower`), and that for each finite set `J` of further constraints some monotone
additive `f` with `f 1 = 1` satisfies the fixed ones and those in `J`. Then some monotone semiring
homomorphism `g : S →+* ℝ` satisfies `g (A i) ≤ c i * g (B i)` for every `i`. -/
theorem exists_character_of_constraints {I : Type*} (hzero : ∀ x : S, 0 ≤ x) (A B : I → S)
    (c : I → ℝ) (fixed : Set I) (lower : ∀ x ≠ 0, ∃ i ∈ fixed, A i = 1 ∧ B i = x)
    (upper : ∀ x, ∃ i ∈ fixed, A i = x ∧ B i = 1)
    (hs : ∀ J : Finset I, ∃ f : S →+ ℝ, f 1 = 1 ∧ Monotone f ∧
      ∀ i, i ∈ fixed ∨ i ∈ J → ∀ U, f (A i * U) ≤ c i * f (B i * U)) :
    ∃ g : S →+* ℝ, Monotone g ∧ ∀ i, g (A i) ≤ c i * g (B i) := by
  choose R hR eR h1 using upper
  let C (i : I) : Set (S → ℝ) := {f | ∀ U, f (A i * U) ≤ c i * f (B i * U)}
  have hC (i : I) : IsClosed (C i) := by
    simp only [C, ofPred_forall]
    exact isClosed_iInter fun U => isClosed_le (by fun_prop) (by fun_prop)
  let V := stateSet (0 : S) 0 ∩ ⋂ i ∈ fixed, C i
  let K := stateSet (0 : S) 0 ∩ ⋂ i, C i
  have hKV : K ⊆ V := fun f hf => ⟨hf.1, mem_iInter₂.mpr fun i _ => mem_iInter.mp hf.2 i⟩
  have hbound (f : S → ℝ) (hf : f ∈ V) (x : S) : f x ∈ Icc 0 (c (R x)) := by
    refine ⟨hf.1.map_zero ▸ hf.1.monotone (hzero x), ?_⟩
    simpa [eR, h1, hf.1.map_one] using mem_iInter₂.mp hf.2 (R x) (hR x) 1
  have hVc : IsCompact V := (isCompact_univ_pi fun x => isCompact_Icc).of_isClosed_subset
    ((isClosed_stateSet 0 0).inter (isClosed_biInter fun i _ => hC i))
    fun f hf x _ => hbound f hf x
  have hKc : IsCompact K :=
    hVc.of_isClosed_subset ((isClosed_stateSet 0 0).inter (isClosed_iInter hC)) hKV
  have hKne : K.Nonempty := by
    obtain ⟨f, hfV, hf⟩ := hVc.inter_iInter_nonempty C hC fun J => by
      obtain ⟨f, hf1, hfm, hfJ⟩ := hs J
      exact ⟨f, ⟨⟨f.map_zero, hf1, f.map_add, hfm, by simp⟩,
        mem_iInter₂.mpr fun i hi => hfJ i (.inl hi)⟩, mem_iInter₂.mpr fun i hi => hfJ i (.inr hi)⟩
    exact ⟨f, hfV.1, hf⟩
  -- Every nonzero element has value at least `1 / n` on `K`.
  have hlower (z : S) (hz : z ≠ 0) : ∃ δ, 0 < δ ∧ ∀ f ∈ K, δ ≤ f z := by
    obtain ⟨i, -, ha, hb⟩ := lower z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c i))
    have hn0 : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
    refine ⟨1 / n, by positivity, fun f hf => ?_⟩
    have h := mem_iInter.mp hf.2 i 1
    simp only [mul_one, ha, hb, hf.1.map_one] at h
    rw [div_le_iff₀' hn0]
    exact h.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn.le)
      (hbound f (hKV hf) z).1)
  obtain ⟨f, hf, hmul⟩ := exists_mul_of_isCompact_convex K (fun x => c (R x)) hKne hKc
    ((convex_stateSet 0 0).inter (convex_iInter fun i f hf g hg a b ha hb _ U => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hf U) ha, mul_le_mul_of_nonneg_left (hg U) hb]))
    (fun f hf => hf.1.map_zero) (fun f hf => hf.1.map_one) (fun f hf => hbound f (hKV hf))
    hlower fun z hz f hf => by
      obtain ⟨δ, hδ, h⟩ := hlower z hz
      have hfz := hδ.trans_le (h f hf)
      refine ⟨hf.1.normalize hzero hfz, mem_iInter.mpr fun i U => ?_⟩
      rw [mul_left_comm z, mul_left_comm z, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mem_iInter.mp hf.2 i (z * U)) hfz.le
  refine ⟨⟨⟨⟨f, hf.1.map_one⟩, hmul⟩, hf.1.map_zero, hf.1.map_add⟩, hf.1.monotone, fun i => ?_⟩
  simpa using mem_iInter.mp hf.2 i 1

end Cslib.SemiringSpectrum
