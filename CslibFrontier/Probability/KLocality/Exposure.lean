/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Probability.KLocality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Probability.KLocality.Energy
import CslibFrontier.Probability.KLocality.Support
import CslibFrontier.Probability.PMF.Simplex

/-!
# Support energies and projection of local laws

Center the low-degree monomials at their prescribed expectations. A nonnegative
linear dependence among the resulting rows normalizes to a law in the marginal
fiber. Its support is contained in that of the maximizer. Farkas' lemma therefore
gives a linear combination strictly negative off the support and nonpositive
everywhere. Its mean is zero, so its negative exposes the support.

## Main definitions

* `HasSupportEnergy k S` means that `S` is the zero set of a nonnegative polynomial
  of degree at most `k`. The empty set is allowed.

## Main results

* `Cslib.BitString.IsKLocal.exists_support_energy` gives a nonnegative polynomial
  vanishing precisely on the support, without assuming full support.
* `isKLocal_uniformOfFinset_iff` characterizes locality of a uniform law by its support.
* `HasSupportEnergy.preimage`, `hasSupportEnergy_iInter` and `hasSupportEnergy_iUnion`
  compose support constraints by substitution, conjunction and disjunction.
* `LocalLift.hasSupportEnergy` charges only a set of hidden words covering the visible
  support. Taking all hidden words gives the degree bound `k * 2 ^ m`.

## References

* [Schlesinger and Grochow][SchlesingerGrochow2026], Corollary `cor:ground-state`
  (lines 578–592 of `main.tex` at revision `692eb639f66fabe12b3fac5b697db8b930d4a225`),
  nonnegative low-degree energy exposing the support of a `k`-local law, and
  Theorem `thm:witness-product` (lines 3265–3291), degree-`k * 2 ^ m` witness-product
  energy from an `m`-hidden-bit lift.
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF Matrix

private theorem exists_nonpos_combination {α γ : Type*} [Fintype α] [Fintype γ]
    (p : PMF α) (A : Matrix α γ ℝ)
    (h : ∀ q : PMF α, (fun x => (q x).toReal) ᵥ* A = 0 → q.support ⊆ p.support) :
    ∃ c : γ → ℝ, A *ᵥ c ≤ fun x => if p x = 0 then -1 else 0 := by
  classical
  rw [Matrix.exists_mulVec_le_iff]
  intro y hy hA
  have hy' (x) : 0 ≤ y x := hy x
  by_cases ht : ∑ x, y x = 0
  · have hy0 : y = 0 := funext fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy' i)).mp ht x (Finset.mem_univ x)
    rw [hy0, zero_dotProduct]
  let t := ∑ x, y x
  have ht' : 0 < t := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hy' x) (Ne.symm ht)
  let hq : (∀ x, 0 ≤ y x / t) ∧ ∑ x, y x / t = 1 :=
    ⟨fun x => div_nonneg (hy' x) ht'.le, by rw [← Finset.sum_div, div_self ht]⟩
  have hsub : (ofRealWeights hq).support ⊆ p.support := by
    apply h
    funext i
    change ∑ x, (ofRealWeights hq x).toReal * A x i = 0
    simp only [ofRealWeights_toReal, div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_eq_zero_iff.mpr (Or.inl (congrFun hA i))
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases hx : p x = 0
  · have h0 : ¬ 0 < y x / t :=
      (mem_support_ofRealWeights_iff hq x).not.mp fun hmem => hsub hmem hx
    rw [le_antisymm (not_lt.mp fun hpos => h0 (div_pos hpos ht')) (hy' x), zero_mul]
  simp [hx]

variable {ι : Type*} {k m : ℕ} {p : PMF (ι → Bool)}

/-- A maximum-entropy law is supported exactly on the zeros of a nonnegative polynomial
of degree at most `k`. The polynomial can be taken to be at least one off the support. -/
theorem IsKLocal.exists_support_energy [Finite ι] (hp : IsKLocal k p) :
    ∃ E ∈ lowDegree ℝ ι k, (∀ x, 0 ≤ E x) ∧ (∀ x, E x = 0 ↔ x ∈ p.support) ∧
      ∀ x ∉ p.support, 1 ≤ E x := by
  classical
  let := Fintype.ofFinite ι
  let J := {s : Finset ι // s.card ≤ k}
  let μ (j : J) := ∑ x, (p x).toReal * monomial ℝ j.val x
  let A : Matrix (ι → Bool) J ℝ := Matrix.of fun x j => monomial ℝ j.val x - μ j
  have hcenter (q : PMF (ι → Bool)) (j : J) :
      ((fun x => (q x).toReal) ᵥ* A) j =
      (∑ x, (q x).toReal * monomial ℝ j.val x) - μ j := by
    simp only [vecMul, dotProduct, A, of_apply, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, sum_toReal, one_mul]
  obtain ⟨c, hc⟩ := exists_nonpos_combination p A fun q hq => by
    apply hp.support_subset
    rw [sameMarginals_iff_monomials]
    intro s hs
    have he := hcenter q ⟨s, hs⟩
    rw [hq, Pi.zero_apply] at he
    exact (sub_eq_zero.mp he.symm).symm
  let E := -(A *ᵥ c)
  have hn (x) : 0 ≤ E x := by
    apply neg_nonneg.mpr
    exact (hc x).trans (by by_cases hx : p x = 0 <;> simp [hx])
  have hpos (x) (hx : x ∉ p.support) : 1 ≤ E x := by
    exact le_neg.mpr (by simpa only [ite_eq_left ((p.apply_eq_zero_iff x).mpr hx)] using hc x)
  refine ⟨E, ?_, hn, ?_, hpos⟩
  · have he : E = -(∑ j, c j • (fun x => A x j)) := by
      funext x
      simp [E, mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [he]
    refine Submodule.neg_mem _ (sum_mem_lowDegree _ fun j _ => Submodule.smul_mem _ _ ?_)
    exact Submodule.sub_mem _ (monomial_mem_lowDegree j.property) (const_mem_lowDegree k (μ j))
  · have hzero : (fun x => (p x).toReal) ᵥ* A = 0 := by
      funext j
      rw [hcenter, Pi.zero_apply, sub_eq_zero]
    have hsum : ∑ x, (p x).toReal * E x = 0 := by
      change (fun x => (p x).toReal) ⬝ᵥ (-(A *ᵥ c)) = 0
      rw [dotProduct_neg, dotProduct_mulVec, hzero, zero_dotProduct, neg_zero]
    intro x
    constructor
    · intro he
      by_contra hx
      exact (zero_lt_one.trans_le (hpos x hx)).ne' he
    intro hx
    have hm := (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      mul_nonneg ENNReal.toReal_nonneg (hn y)).mp hsum x (Finset.mem_univ x)
    exact (mul_eq_zero.mp hm).resolve_left (ENNReal.toReal_pos hx (p.apply_ne_top x)).ne'

/-- The set `S` is cut out by a nonnegative energy of degree at most `k`.
This is a condition on allowed words, independent of the probabilities on them. -/
@[expose] def HasSupportEnergy (k : ℕ) (S : Set (ι → Bool)) : Prop :=
  ∃ E ∈ lowDegree ℝ ι k, (∀ x, 0 ≤ E x) ∧ ∀ x, E x = 0 ↔ x ∈ S

/-- A uniform law is local exactly when its support has a low-degree energy. -/
theorem isKLocal_uniformOfFinset_iff [Finite ι] {A : Finset (ι → Bool)} (hA : A.Nonempty) :
    IsKLocal k (uniformOfFinset A hA) ↔ HasSupportEnergy k (A : Set (ι → Bool)) := by
  constructor
  · intro h
    obtain ⟨E, hd, hn, hz, _⟩ := h.exists_support_energy
    exact ⟨E, hd, hn, fun x => (hz x).trans (mem_support_uniformOfFinset_iff hA x)⟩
  rintro ⟨E, hd, hn, hz⟩
  exact isKLocal_uniformOfFinset_of_energy A hA hd hn hz

/-- Substituting degree-`d` bits into a support constraint multiplies its order by `d`.
In particular, constants, copies and complemented bits preserve the order. -/
theorem HasSupportEnergy.preimage {κ : Type*} {d : ℕ} {S : Set (ι → Bool)}
    (h : HasSupportEnergy k S) (φ : (κ → Bool) → ι → Bool)
    (hφ : ∀ i, (fun x => bitVal ℝ (φ x i)) ∈ lowDegree ℝ κ d) :
    HasSupportEnergy (k * d) (φ ⁻¹' S) := by
  obtain ⟨E, hd, hn, hz⟩ := h
  exact ⟨E ∘ φ, comp_mem_lowDegree_mul hφ hd, fun x => hn _, fun x => hz _⟩

/-- Conjunction preserves the degree budget, even when the constraints overlap. -/
theorem hasSupportEnergy_iInter {J : Type*} [Finite J] {S : J → Set (ι → Bool)}
    (h : ∀ j, HasSupportEnergy k (S j)) : HasSupportEnergy k (⋂ j, S j) := by
  classical
  let := Fintype.ofFinite J
  choose E hd hn hz using h
  refine ⟨∑ j, E j, sum_mem_lowDegree _ (fun j _ => hd j), ?_, ?_⟩
  · intro x
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => hn j x
  intro x
  rw [Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j x)]
  simp only [hz, Set.mem_iInter, Finset.mem_univ, forall_const]

/-- A union of `n` zero sets costs at most `n` times the degree, by multiplying energies. -/
theorem hasSupportEnergy_iUnion {J : Type*} [Finite J] {S : J → Set (ι → Bool)}
    (h : ∀ j, HasSupportEnergy k (S j)) :
    HasSupportEnergy (k * Nat.card J) (⋃ j, S j) := by
  classical
  let := Fintype.ofFinite J
  choose E hd hn hz using h
  refine ⟨∏ j, E j, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm, Nat.card_eq_fintype_card]
    simpa only [Finset.card_univ] using prod_mem_lowDegree Finset.univ (fun j _ => hd j)
  · intro x
    rw [Finset.prod_apply]
    exact Finset.prod_nonneg fun j _ => hn j x
  intro x
  simp only [Finset.prod_apply, Finset.prod_eq_zero_iff, hz, Finset.mem_univ, true_and,
    Set.mem_iUnion]

/-- A set of hidden words meeting every supported visible fiber suffices for elimination.
No uniqueness is needed. The degree depends on the size of this cover. -/
theorem LocalLift.hasSupportEnergy [Finite ι] {H : Type*} [Finite H] (L : LocalLift k p H)
    (Y : Finset (H → Bool)) (hY : ∀ x ∈ p.support, ∃ y ∈ Y, Sum.elim x y ∈ L.joint.support) :
    HasSupportEnergy (k * Y.card) p.support := by
  let φ (y : ↥Y) (x : ι → Bool) := Sum.elim x y.val
  have he : p.support = ⋃ y : ↥Y, φ y ⁻¹' L.joint.support := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨y, hy, hz⟩ := hY x hx
      exact ⟨⟨y, hy⟩, hz⟩
    rintro ⟨y, hy⟩
    rw [← L.marginal, PMF.support_map]
    exact ⟨φ y x, hy, rfl⟩
  obtain ⟨E, hd, hn, hz, _⟩ := L.isKLocal.exists_support_energy
  have h : HasSupportEnergy k L.joint.support := ⟨E, hd, hn, hz⟩
  have hcard : Nat.card ↥Y = Y.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [he, ← hcard]
  apply hasSupportEnergy_iUnion
  intro y
  simpa only [Nat.mul_one] using h.preimage (d := 1) (φ y) (by
    rintro (i | i)
    · exact bitVal_mem_lowDegree i
    exact const_mem_lowDegree 1 (bitVal ℝ (y.val i)))

/-- Eliminating all hidden words gives a nonnegative degree-`k * 2 ^ m` energy
for the visible support, with no restriction on the positive masses. -/
theorem localizationComplexity_le_imp_exists_energy [Finite ι]
    (h : localizationComplexity k p ≤ m) : HasSupportEnergy (k * 2 ^ m) p.support := by
  classical
  obtain ⟨l, hl, r, hr, rfl⟩ := localizationComplexity_le_iff.mp h
  let L : LocalLift k (r.map fun z => z ∘ Sum.inl) (Fin l) := ⟨r, hr, rfl⟩
  have cover := L.hasSupportEnergy Finset.univ (by
    rw [PMF.support_map]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z ∘ Sum.inr, Finset.mem_univ _, by rwa [Sum.elim_comp_inl_inr]⟩)
  obtain ⟨E, hd, hn, hz⟩ := cover
  refine ⟨E, lowDegree_mono ?_ hd, hn, hz⟩
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by decide) hl)

end Cslib.BitString
