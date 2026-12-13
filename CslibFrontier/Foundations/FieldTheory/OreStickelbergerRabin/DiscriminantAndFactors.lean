/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.OreStickelbergerRabin.GaussRabin
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ring

/-!
# Monic Discriminant Multiplicativity and Irreducible Factor Counting

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) foundation for the
Stickelberger–Carlitz–Swan discriminant parity theorems: monic polynomial discriminant
multiplicativity over arbitrary commutative rings and distinct monic irreducible factor counting
over finite fields [Swan1962], [LidlNiederreiter1997].

## Main definitions

* `Cslib.FieldTheory.OreStickelberger.monicIrredFactorCount`: number of distinct monic irreducible
  factors of a polynomial `f ∈ F[X]` (returning `0` when `f.natDegree = 0`).
* `Cslib.FieldTheory.OreStickelberger.monicIrredFactorSet`: finite set of distinct monic
  irreducible factors of `f ∈ F[X]`, characterized by `mem_monicIrredFactorSet_iff`.
* `Cslib.FieldTheory.OreStickelberger.MonicIrredFactorSpec`: `Prop`-valued specification bundling
  the factorization `f = ∏ g ∈ monicIrredFactorSet F f, g`, cardinality agreement, and per-factor
  properties for squarefree monic polynomials.

## Main results

* `Cslib.FieldTheory.OreStickelberger.discr_mul_of_monic`:
  `(f * g).discr = f.discr * g.discr * Res(f, g) ^ 2` for monic `f, g` over any `CommRing`.
* `Cslib.FieldTheory.OreStickelberger.discr_eq_prod_sub_sq`:
  the discriminant of a split monic polynomial `∏ i, (X - C (α i))` equals
  `(∏ i, ∏ j ∈ Finset.Ioi i, (α j - α i)) ^ 2`.
* `Cslib.FieldTheory.OreStickelberger.monicIrredFactorCount_of_irreducible`:
  every irreducible polynomial over a finite field has `monicIrredFactorCount F f = 1`.

## Implementation notes

`discr_mul_of_monic` is proved first for split polynomials over a field via ordered root-difference
products (`discr_eq_prod_sub_sq` and `prod_sub_append`), then lifted to the universal polynomial
ring `ℤ[c₀, …, c_{m+n-1}]` inside `AlgebraicClosure (FractionRing R₀)` and specialized to any
commutative ring `R`. Frobenius root orbits, Euler's criterion, and the parity theorems built on
this infrastructure live in `OreStickelbergerRabin.StickelbergerSwan`.

## References

* [R. G. Swan, *Factorization of polynomials over finite fields*][Swan1962], Section 2.
* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997].
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.OreStickelberger

open scoped BigOperators

universe u v

/-! ### 1. Discriminant-resultant identities and multiplicativity -/

/-- For a monic polynomial `f` of degree `≥ 1` over a commutative ring,
`f.discr = (-1) ^ (deg f * (deg f - 1) / 2) * Res(f, f')`. -/
theorem discr_eq_sign_mul_resultant {R : Type u} [CommRing R]
    {f : Polynomial R} (hf : f.Monic) (hn : 1 ≤ f.natDegree) :
    f.discr = (-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      Polynomial.resultant f f.derivative f.natDegree (f.natDegree - 1) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hn
  have hdeg : 0 < f.degree := by
    rw [Polynomial.degree_eq_natDegree hf0]
    exact_mod_cast hn
  rw [Polynomial.resultant_deriv hdeg, hf.leadingCoeff, mul_one, ← mul_assoc, ← mul_pow,
    mul_neg_one, neg_neg, one_pow, one_mul]

/-- Discriminants of monic polynomials commute with arbitrary ring homomorphisms. -/
theorem discr_map_of_monic {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (φ : R →+* S) {f : Polynomial R} (hf : f.Monic) :
    (f.map φ).discr = φ f.discr := by
  by_cases hnt : Nontrivial S
  · have : Nontrivial R := RingHom.domain_nontrivial φ
    by_cases hdeg0 : f.natDegree = 0
    · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg0
      have h1R : (1 : Polynomial R).discr = 1 := by simpa using Polynomial.discr_C (1 : R)
      have h1S : (1 : Polynomial S).discr = 1 := by simpa using Polynomial.discr_C (1 : S)
      rw [hf1, Polynomial.map_one, h1S, h1R, map_one]
    · have hpos : 1 ≤ f.natDegree := by omega
      have hfm : (f.map φ).Monic := hf.map φ
      have hdeg : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
      rw [discr_eq_sign_mul_resultant hfm (hdeg.symm ▸ hpos),
        discr_eq_sign_mul_resultant hf hpos, hdeg, Polynomial.derivative_map, map_mul, map_pow,
        map_neg, map_one, Polynomial.resultant_map_map]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

private theorem resultant_prod_X_sub_C_derivative {K : Type v} [Field K] {n : ℕ} (α : Fin n → K) :
    Polynomial.resultant (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i)))
        (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).derivative n (n - 1) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
  classical
  set f : Polynomial K := ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))
  have hf_deg : f.natDegree = n := by
    dsimp only [f]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (α i))]
    simp [Finset.sum_const]
  have hderiv_le : f.derivative.natDegree ≤ n - 1 := by
    have := Polynomial.natDegree_derivative_le f
    omega
  have hres_prod : Polynomial.resultant f f.derivative f.natDegree (n - 1) =
      ∏ i : Fin n, Polynomial.resultant (Polynomial.X - Polynomial.C (α i)) f.derivative
        (Polynomial.X - Polynomial.C (α i)).natDegree (n - 1) := by
    dsimp only [f]
    refine Polynomial.resultant_prod_left Finset.univ
      (fun i => Polynomial.X - Polynomial.C (α i)) f.derivative (n - 1) ?_ hderiv_le
    simp [Polynomial.leadingCoeff_X_sub_C]
  conv_lhs =>
    arg 3
    rw [← hf_deg]
  rw [hres_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.natDegree_X_sub_C,
    Polynomial.resultant_X_sub_C_left f.derivative (n - 1) (α i) hderiv_le]
  have hderiv_f : f.derivative =
      ∑ k : Fin n, ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (α j)) := by
    simp only [f, Polynomial.derivative_prod_finset, Polynomial.derivative_X_sub_C, mul_one]
  rw [hderiv_f]
  change (Polynomial.evalRingHom (α i)) _ = _
  rw [map_sum, Finset.sum_eq_single i]
  · rw [map_prod]
    exact Finset.prod_congr rfl fun j _ => by simp [Polynomial.coe_evalRingHom]
  · intro k _ hki
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩)
      (by simp [Polynomial.coe_evalRingHom])
  · exact fun h => absurd (Finset.mem_univ i) h

/-- Partition of off-diagonal pairs in `Fin n × Fin n` into strictly increasing and strictly
decreasing pairs. -/
private structure OffDiagFinPartition (n : ℕ) : Prop where
  union_eq : (Finset.univ.filter fun p : Fin n × Fin n => p.fst ≠ p.snd) =
    (Finset.univ.filter fun p : Fin n × Fin n => p.fst < p.snd) ∪
      (Finset.univ.filter fun p : Fin n × Fin n => p.snd < p.fst)
  disjoint : Disjoint
    (Finset.univ.filter fun p : Fin n × Fin n => p.fst < p.snd)
    (Finset.univ.filter fun p : Fin n × Fin n => p.snd < p.fst)
  gt_eq_swap : (Finset.univ.filter fun p : Fin n × Fin n => p.snd < p.fst) =
    (Finset.univ.filter fun p : Fin n × Fin n => p.fst < p.snd).image Prod.swap

private theorem ne_fin_prod_eq_lt_union_gt (n : ℕ) : OffDiagFinPartition n := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt
  · exact Finset.disjoint_left.mpr fun p hp1 hp2 =>
      lt_asymm (Finset.mem_filter.mp hp1).right (Finset.mem_filter.mp hp2).right
  · ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    exact ⟨fun h => ⟨j, i, h, rfl, rfl⟩, fun ⟨_, _, hab, h1, h2⟩ => h1 ▸ h2 ▸ hab⟩

private theorem card_lt_fin_prod (n : ℕ) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.fst < p.snd).card = n * (n - 1) / 2 := by
  let ltSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst < p.snd
  let neSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst ≠ p.snd
  have hpart := ne_fin_prod_eq_lt_union_gt n
  have h2 : 2 * ltSet.card = neSet.card := by
    dsimp only [ltSet, neSet]
    rw [hpart.union_eq, Finset.card_union_of_disjoint hpart.disjoint, hpart.gt_eq_swap,
      Finset.card_image_of_injective _ Prod.swap_injective, two_mul]
  have hne_card : neSet.card = n * (n - 1) := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n × Fin n))) (fun p : Fin n × Fin n => p.fst ≠ p.snd)
    have hdiag_eq : (Finset.univ.filter fun p : Fin n × Fin n => ¬ p.fst ≠ p.snd) =
        Finset.univ.image (fun i : Fin n => (i, i)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image,
        Prod.mk.injEq]
      exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨_, h1, h2⟩ => h1.symm.trans h2⟩
    rw [hdiag_eq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).left),
      Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsplit
    have hmul : n * (n - 1) + n = n * n := by
      cases n with
      | zero => simp
      | succ m => simp [Nat.mul_succ]
    change neSet.card + n = n * n at hsplit
    omega
  change ltSet.card = n * (n - 1) / 2
  omega

/-- The discriminant of a split monic polynomial `∏ i, (X - C (α i))` equals the square of the
ordered root-difference product `∏ i, ∏ j ∈ Finset.Ioi i, (α j - α i)`. -/
theorem discr_eq_prod_sub_sq {K : Type v} [Field K] {n : ℕ} (α : Fin n → K) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))).discr =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) ^ 2 := by
  classical
  set f : Polynomial K := ∏ i : Fin n, (Polynomial.X - Polynomial.C (α i))
  have hf_mon : f.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (α i)
  have hf_deg : f.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (α i))]
    simp [Finset.sum_const]
  by_cases hn0 : n = 0
  · subst hn0
    have hf1 : f = 1 := by simp [f]
    have h1 : (1 : Polynomial K).discr = 1 := by simpa using Polynomial.discr_C (1 : K)
    rw [hf1, h1]
    simp
  -- Partition off-diagonal pairs `(i, j)` into `i < j` and `j < i`.
  let ltSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst < p.snd
  let gtSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.snd < p.fst
  let neSet : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.fst ≠ p.snd
  have hpart := ne_fin_prod_eq_lt_union_gt n
  have hprod_ne : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j)) =
      ∏ p ∈ neSet, (α p.fst - α p.snd) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => (p.fst, p.snd))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).right).left.symm⟩)
      (fun p₁ _ p₂ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun p hp => ⟨⟨p.fst, p.snd⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).right.symm, Finset.mem_univ _⟩⟩, rfl⟩)
      (fun _ _ => rfl)
  have hgt_prod : (∏ p ∈ gtSet, (α p.fst - α p.snd)) =
      ∏ p ∈ ltSet, (α p.snd - α p.fst) := by
    dsimp only [gtSet, ltSet]
    rw [hpart.gt_eq_swap, Finset.prod_image fun _ _ _ _ h => Prod.swap_injective h]
    rfl
  have hlt_prod : (∏ p ∈ ltSet, (α p.fst - α p.snd)) =
      (-1 : K) ^ ltSet.card * ∏ p ∈ ltSet, (α p.snd - α p.fst) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => by ring
  have hlt_card : ltSet.card = n * (n - 1) / 2 := card_lt_fin_prod n
  have hvm : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (α j - α i)) =
      ∏ p ∈ ltSet, (α p.snd - α p.fst) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun p _ => (p.fst, p.snd))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).right⟩)
      (fun p₁ _ p₂ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun p hp => ⟨⟨p.fst, p.snd⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_Ioi.mpr (Finset.mem_filter.mp hp).right⟩, rfl⟩)
      (fun _ _ => rfl)
  -- Combine the two triangular products and cancel `(-1) ^ (n * (n - 1) / 2)`.
  rw [discr_eq_sign_mul_resultant hf_mon (by omega), hf_deg, resultant_prod_X_sub_C_derivative α,
    hprod_ne]
  dsimp only [neSet]
  rw [hpart.union_eq, Finset.prod_union hpart.disjoint]
  change (-1 : K) ^ (n * (n - 1) / 2) *
      ((∏ p ∈ ltSet, (α p.fst - α p.snd)) * ∏ p ∈ gtSet, (α p.fst - α p.snd)) = _
  rw [hgt_prod, hlt_prod, hlt_card, hvm, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_neg_one, neg_neg,
    one_pow, one_mul, sq]

/-- Rewrite a product over a mapped list multiset as a `Fin`-indexed product. -/
theorem prod_multiset_ofList_map_eq_fin {α R : Type*} [CommMonoid R]
    (l : List α) (g : α → R) :
    ((Multiset.ofList l).map g).prod = ∏ i : Fin l.length, g (l.get i) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [Multiset.map_coe, Multiset.prod_coe, List.map_cons, List.prod_cons,
      List.length_cons, Fin.prod_univ_succ, List.get_eq_getElem, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    congr 1

private theorem prod_sub_append {K : Type v} [CommRing K] {m n : ℕ}
    (α : Fin m → K) (β : Fin n → K) :
    (∏ k : Fin (m + n), ∏ l ∈ Finset.Ioi k, (Fin.append α β l - Fin.append α β k)) =
      (∏ i : Fin m, ∏ i' ∈ Finset.Ioi i, (α i' - α i)) *
        (∏ j : Fin n, ∏ j' ∈ Finset.Ioi j, (β j' - β j)) *
        ∏ i : Fin m, ∏ j : Fin n, (β j - α i) := by
  let γ : Fin (m + n) → K := Fin.append α β
  change (∏ k : Fin (m + n), ∏ l ∈ Finset.Ioi k, (γ l - γ k)) = _
  rw [Fin.prod_univ_add]
  have h1 : (∏ i : Fin m, ∏ k ∈ Finset.Ioi (Fin.castAdd n i), (γ k - γ (Fin.castAdd n i))) =
      (∏ i : Fin m, ∏ i' ∈ Finset.Ioi i, (α i' - α i)) *
        ∏ i : Fin m, ∏ j : Fin n, (β j - α i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsplit : Finset.Ioi (Fin.castAdd n i) =
        (Finset.Ioi i).image (Fin.castAdd n) ∪ Finset.univ.image (Fin.natAdd m) := by
      ext k
      simp only [Finset.mem_Ioi, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Fin.lt_def, Fin.val_castAdd]
      constructor
      · intro hk
        by_cases hkm : k.val < m
        · exact Or.inl ⟨⟨k.val, hkm⟩, hk, Fin.ext rfl⟩
        · exact Or.inr ⟨⟨k.val - m, Nat.sub_lt_left_of_lt_add (not_lt.mp hkm) k.isLt⟩,
            Fin.ext (Nat.add_sub_of_le (not_lt.mp hkm))⟩
      · rintro (⟨i', hi', rfl⟩ | ⟨j, rfl⟩)
        · exact hi'
        · exact lt_of_lt_of_le i.isLt (Nat.le_add_right m j.val)
    have hdisj : Disjoint ((Finset.Ioi i).image (Fin.castAdd n))
        (Finset.univ.image (Fin.natAdd m)) := by
      refine Finset.disjoint_left.mpr fun k hk1 hk2 => ?_
      obtain ⟨i', _, rfl⟩ := Finset.mem_image.mp hk1
      obtain ⟨j, _, h⟩ := Finset.mem_image.mp hk2
      have hv : m + j.val = i'.val := congrArg Fin.val h
      exact absurd (hv ▸ Nat.le_add_right m j.val) (not_le.mpr i'.isLt)
    rw [hsplit, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h => Fin.castAdd_injective m n h),
      Finset.prod_image (fun _ _ _ _ h => Fin.natAdd_injective n m h)]
    simp [γ]
  have h2 : (∏ j : Fin n, ∏ k ∈ Finset.Ioi (Fin.natAdd m j), (γ k - γ (Fin.natAdd m j))) =
      ∏ j : Fin n, ∏ j' ∈ Finset.Ioi j, (β j' - β j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have himg : Finset.Ioi (Fin.natAdd m j) = (Finset.Ioi j).image (Fin.natAdd m) := by
      ext k
      simp only [Finset.mem_Ioi, Finset.mem_image, Fin.lt_def, Fin.val_natAdd]
      constructor
      · intro hk
        exact ⟨⟨k.val - m, Nat.sub_lt_left_of_lt_add (by omega) k.isLt⟩,
          Nat.lt_sub_of_add_lt (Nat.add_comm m j.val ▸ hk),
          Fin.ext (Nat.add_sub_of_le (by omega))⟩
      · rintro ⟨j', hj', rfl⟩
        exact Nat.add_lt_add_left hj' m
    rw [himg, Finset.prod_image (fun _ _ _ _ h => Fin.natAdd_injective n m h)]
    simp [γ]
  rw [h1, h2]
  ring

private theorem discr_mul_of_splits {K : Type v} [Field K] {f g : Polynomial K}
    (hf : f.Monic) (hg : g.Monic) (hfs : f.Splits) (hgs : g.Splits) :
    (f * g).discr =
      f.discr * g.discr *
        (Polynomial.resultant f g f.natDegree g.natDegree) ^ 2 := by
  classical
  -- Step 1: enumerate the root multisets of `f` and `g` as `Fin`-indexed tuples `α`, `β`.
  have hf_eq : f = (f.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    hfs.eq_prod_roots_of_monic hf
  have hg_eq : g = (g.roots.map fun b => Polynomial.X - Polynomial.C b).prod :=
    hgs.eq_prod_roots_of_monic hg
  obtain ⟨lf, hlf⟩ := Quotient.exists_rep f.roots
  obtain ⟨lg, hlg⟩ := Quotient.exists_rep g.roots
  set m := lf.length
  set n := lg.length
  let α : Fin m → K := fun i => lf.get i
  let β : Fin n → K := fun j => lg.get j
  have hf_prod : f = ∏ i : Fin m, (Polynomial.X - Polynomial.C (α i)) := by
    rw [hf_eq, ← hlf]
    exact prod_multiset_ofList_map_eq_fin lf (fun a => Polynomial.X - Polynomial.C a)
  have hg_prod : g = ∏ j : Fin n, (Polynomial.X - Polynomial.C (β j)) := by
    rw [hg_eq, ← hlg]
    exact prod_multiset_ofList_map_eq_fin lg (fun b => Polynomial.X - Polynomial.C b)
  let γ : Fin (m + n) → K := Fin.append α β
  have hfg_prod : f * g = ∏ k : Fin (m + n), (Polynomial.X - Polynomial.C (γ k)) := by
    rw [hf_prod, hg_prod, Fin.prod_univ_add]
    simp [γ]
  -- Step 2: rewrite discriminants via ordered root differences and `Res(f, g)` via root pairs.
  rw [hfg_prod, discr_eq_prod_sub_sq, hf_prod, discr_eq_prod_sub_sq,
    hg_prod, discr_eq_prod_sub_sq]
  have hres_eq : Polynomial.resultant
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (α i)))
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (β j)))
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (α i))).natDegree
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (β j))).natDegree =
      ∏ i : Fin m, ∏ j : Fin n, (α i - β j) := by
    rw [← hf_prod, ← hg_prod, Polynomial.resultant_eq_prod_roots_sub f g hf hg hfs hgs,
      ← hlf, ← hlg]
    have hprod_fin : ∀ (l₁ l₂ : List K),
        ((Multiset.ofList l₁ ×ˢ Multiset.ofList l₂).map fun ij => ij.fst - ij.snd).prod =
          ∏ i : Fin l₁.length, ∏ j : Fin l₂.length, (l₁.get i - l₂.get j) := by
      intro l₁ l₂
      induction l₁ with
      | nil => simp
      | cons a l₁ ih =>
        simp only [Multiset.coe_product, Multiset.map_coe, Multiset.prod_coe, List.product_cons,
          List.map_append, List.prod_append, List.length_cons, Fin.prod_univ_succ,
          List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ]
        congr 1
        · simp [List.map_map, Function.comp_def]
        · simpa [Multiset.coe_product, Multiset.map_coe, Multiset.prod_coe] using ih
    exact hprod_fin lf lg
  rw [hres_eq, prod_sub_append α β, mul_pow, mul_pow]
  congr 1
  have h1 : (∏ i : Fin m, ∏ j : Fin n, (β j - α i)) =
      ∏ i : Fin m, (-1 : K) ^ n * ∏ j : Fin n, (α i - β j) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : (-1 : K) ^ n = ∏ _ : Fin n, (-1 : K) := by simp
    rw [hc, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ => by ring
  have hexp : n * (m * 2) = 2 * (n * m) := by ring
  rw [h1, Finset.prod_mul_distrib, mul_pow, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul, ← pow_mul, hexp, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Multiplicativity of `Polynomial.discr` over every commutative ring `R`:
`(f * g).discr = f.discr * g.discr * Res(f, g) ^ 2` for monic `f, g ∈ R[X]`. -/
theorem discr_mul_of_monic {R : Type u} [CommRing R] {f g : Polynomial R}
    (hf : f.Monic) (hg : g.Monic) :
    (f * g).discr =
      f.discr * g.discr *
        (Polynomial.resultant f g f.natDegree g.natDegree) ^ 2 := by
  by_cases hnt : Nontrivial R
  · -- Prove the universal identity over `ℤ[c₀, …, c_{m+n-1}]` inside its algebraic closure, then
    -- specialize along the evaluation homomorphism into `R`.
    set m := f.natDegree
    set n := g.natDegree
    let R₀ := MvPolynomial (Fin (m + n)) ℤ
    let f₀ : Polynomial R₀ :=
      Cslib.NumberTheory.monicOfTuple m (fun i : Fin m => MvPolynomial.X (Fin.castAdd n i))
    let g₀ : Polynomial R₀ :=
      Cslib.NumberTheory.monicOfTuple n (fun j : Fin n => MvPolynomial.X (Fin.natAdd m j))
    have hf₀_mon : f₀.Monic := Cslib.NumberTheory.monicOfTuple_monic m _
    have hg₀_mon : g₀.Monic := Cslib.NumberTheory.monicOfTuple_monic n _
    have hf₀_deg : f₀.natDegree = m := Cslib.NumberTheory.monicOfTuple_natDegree m _
    have hg₀_deg : g₀.natDegree = n := Cslib.NumberTheory.monicOfTuple_natDegree n _
    let K := AlgebraicClosure (FractionRing R₀)
    let emb : R₀ →+* K := (algebraMap (FractionRing R₀) K).comp (algebraMap R₀ (FractionRing R₀))
    have hemb_inj : Function.Injective emb :=
      (algebraMap (FractionRing R₀) K).injective.comp
        (IsFractionRing.injective R₀ (FractionRing R₀))
    have hK_eq : (f₀.map emb * g₀.map emb).discr =
        (f₀.map emb).discr * (g₀.map emb).discr *
          (Polynomial.resultant (f₀.map emb) (g₀.map emb)
            (f₀.map emb).natDegree (g₀.map emb).natDegree) ^ 2 :=
      discr_mul_of_splits (hf₀_mon.map emb) (hg₀_mon.map emb)
        (IsAlgClosed.splits _) (IsAlgClosed.splits _)
    have hR₀_eq : (f₀ * g₀).discr =
        f₀.discr * g₀.discr *
          (Polynomial.resultant f₀ g₀ f₀.natDegree g₀.natDegree) ^ 2 := by
      apply hemb_inj
      rw [← discr_map_of_monic emb (hf₀_mon.mul hg₀_mon), Polynomial.map_mul, hK_eq,
        discr_map_of_monic emb hf₀_mon, discr_map_of_monic emb hg₀_mon,
        hf₀_mon.natDegree_map emb, hg₀_mon.natDegree_map emb,
        Polynomial.resultant_map_map, map_mul, map_mul, map_pow]
    let evalR : R₀ →+* R :=
      MvPolynomial.eval₂Hom (Int.castRingHom R)
        (Fin.append (fun i : Fin m => f.coeff i.val) (fun j : Fin n => g.coeff j.val))
    have hmap_generic : ∀ {d : ℕ} (h : Polynomial R) (_hh : h.Monic) (_hd : h.natDegree = d)
        (idx : Fin d → Fin (m + n)),
        (∀ i : Fin d, evalR (MvPolynomial.X (idx i)) = h.coeff i.val) →
        (Cslib.NumberTheory.monicOfTuple d (fun i : Fin d => MvPolynomial.X (idx i))).map evalR =
          h := by
      intro d h hh hd idx hidx
      conv_rhs => rw [Cslib.NumberTheory.eq_monicOfTuple_of_monic_deg hh hd]
      simp only [Cslib.NumberTheory.monicOfTuple, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hidx i]
    have hf_map : f₀.map evalR = f :=
      hmap_generic f hf rfl (Fin.castAdd n) fun i => by
        dsimp only [evalR]
        rw [MvPolynomial.eval₂Hom_X', Fin.append_left]
    have hg_map : g₀.map evalR = g :=
      hmap_generic g hg rfl (Fin.natAdd m) fun j => by
        dsimp only [evalR]
        rw [MvPolynomial.eval₂Hom_X', Fin.append_right]
    have hspec := congrArg evalR hR₀_eq
    rw [← discr_map_of_monic evalR (hf₀_mon.mul hg₀_mon), Polynomial.map_mul, hf_map, hg_map,
      map_mul, map_mul, map_pow, ← discr_map_of_monic evalR hf₀_mon,
      ← discr_map_of_monic evalR hg₀_mon, hf_map, hg_map, hf₀_deg, hg₀_deg,
      ← Polynomial.resultant_map_map, hf_map, hg_map] at hspec
    exact hspec
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

/-! ### 2. Distinct monic irreducible factor counting -/

/-- Number of distinct monic irreducible factors of a nonzero polynomial `f ∈ F[X]` over a finite
field `F` (returns `0` whenever `f.natDegree = 0`, in particular for `f = 0`). -/
@[expose] noncomputable def monicIrredFactorCount (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] (f : Polynomial F) : ℕ :=
  ∑ d ∈ Finset.Icc 1 f.natDegree,
    ((monicIrredOfDeg F d).filter fun g =>
      ∀ j : Fin g.natDegree, (f %ₘ g).coeff j.val = 0).card

/-- Finite set of distinct monic irreducible factors of a nonzero polynomial `f ∈ F[X]` over a
finite field `F` (returns `∅` whenever `f.natDegree = 0`, in particular for `f = 0`). -/
noncomputable def monicIrredFactorSet (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] (f : Polynomial F) : Finset (Polynomial F) :=
  (Finset.Icc 1 f.natDegree).biUnion fun d =>
    (monicIrredOfDeg F d).filter fun g => ∀ j : Fin g.natDegree, (f %ₘ g).coeff j.val = 0

/-- Specification of the monic irreducible factorization of a monic squarefree polynomial `f`
over a finite field `F`. -/
structure MonicIrredFactorSpec (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (f : Polynomial F) : Prop where
  /-- `f` equals the product of its distinct monic irreducible factors. -/
  eq_prod : f = ∏ g ∈ monicIrredFactorSet F f, g
  /-- `monicIrredFactorCount F f` equals the cardinality of `monicIrredFactorSet F f`. -/
  count_eq_card : monicIrredFactorCount F f = (monicIrredFactorSet F f).card
  /-- Every member of `monicIrredFactorSet F f` is monic. -/
  monic_of_mem : ∀ g ∈ monicIrredFactorSet F f, g.Monic
  /-- Every member of `monicIrredFactorSet F f` is irreducible. -/
  irreducible_of_mem : ∀ g ∈ monicIrredFactorSet F f, Irreducible g
  /-- Every member of `monicIrredFactorSet F f` has degree at least `1`. -/
  one_le_natDegree_of_mem : ∀ g ∈ monicIrredFactorSet F f, 1 ≤ g.natDegree
  /-- Every member of `monicIrredFactorSet F f` divides `f`. -/
  dvd_of_mem : ∀ g ∈ monicIrredFactorSet F f, g ∣ f

/-- For a monic polynomial `g` of degree `≥ 1`, divisibility `g ∣ f` is equivalent to vanishing
of all degree-`< g.natDegree` coefficients of `f %ₘ g`. -/
private theorem forall_coeff_modByMonic_eq_zero_iff_dvd {F : Type u} [Field F]
    {f g : Polynomial F} (hg_mon : g.Monic) (hg_dpos : 1 ≤ g.natDegree) :
    (∀ j : Fin g.natDegree, (f %ₘ g).coeff j.val = 0) ↔ g ∣ f := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hg_mon]
  constructor
  · intro hcoeff
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < g.natDegree
    · exact hcoeff ⟨k, hk⟩
    · have hlt : (f %ₘ g).natDegree < g.natDegree :=
        Polynomial.natDegree_modByMonic_lt f hg_mon fun h1 => by
          have := congrArg Polynomial.natDegree h1
          rw [Polynomial.natDegree_one] at this
          omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt (not_lt.mp hk))
  · intro h0 j
    rw [h0, Polynomial.coeff_zero]

section MonicIrredFactors

variable (F : Type u) [Field F] [Fintype F] [DecidableEq F]

/-- Membership in `monicIrredFactorSet F f` characterizes the monic irreducible divisors of a
nonzero polynomial `f ∈ F[X]` (and is empty whenever `f = 0`). -/
@[simp]
theorem mem_monicIrredFactorSet_iff {f g : Polynomial F} :
    g ∈ monicIrredFactorSet F f ↔ f ≠ 0 ∧ g.Monic ∧ Irreducible g ∧ g ∣ f := by
  classical
  simp only [monicIrredFactorSet, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨d, hd, hg_mem, hcoeff⟩
    obtain ⟨hg_mon, _, hg_irr⟩ := (mem_monicIrredOfDeg_iff F d g).mp hg_mem
    have hf0 : f ≠ 0 := by
      intro hf
      subst hf
      rw [Polynomial.natDegree_zero] at hd
      omega
    exact ⟨hf0, hg_mon, hg_irr,
      (forall_coeff_modByMonic_eq_zero_iff_dvd hg_mon hg_irr.natDegree_pos).mp hcoeff⟩
  · rintro ⟨hf0, hg_mon, hg_irr, hg_dvd⟩
    have hd_pos := hg_irr.natDegree_pos
    have hd_le : g.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hg_dvd hf0
    have hg_mem : g ∈ monicIrredOfDeg F g.natDegree :=
      (mem_monicIrredOfDeg_iff F g.natDegree g).mpr ⟨hg_mon, rfl, hg_irr⟩
    exact ⟨g.natDegree, ⟨hd_pos, hd_le⟩, hg_mem,
      (forall_coeff_modByMonic_eq_zero_iff_dvd hg_mon hd_pos).mpr hg_dvd⟩

/-- Every monic squarefree polynomial `f ∈ F[X]` factors as the product of its distinct monic
irreducible factors `monicIrredFactorSet F f`, counted by `monicIrredFactorCount F f`. -/
theorem squarefree_eq_prod_monicIrredFactors {f : Polynomial F}
    (hf : f.Monic) (hsq : Squarefree f) : MonicIrredFactorSpec F f := by
  classical
  let filt (d : ℕ) : Finset (Polynomial F) :=
    (monicIrredOfDeg F d).filter fun g => ∀ j : Fin g.natDegree, (f %ₘ g).coeff j.val = 0
  let S : Finset (Polynomial F) := monicIrredFactorSet F f
  have hS_def : S = (Finset.Icc 1 f.natDegree).biUnion filt := rfl
  -- Step 1: distinct degree slices are disjoint, so `monicIrredFactorCount F f = S.card`.
  have hdisj : ((Finset.Icc 1 f.natDegree : Finset ℕ) : Set ℕ).PairwiseDisjoint filt := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    have h1 := ((mem_monicIrredOfDeg_iff F d₁ g).mp (Finset.mem_filter.mp hg1).left).right.left
    have h2 := ((mem_monicIrredOfDeg_iff F d₂ g).mp (Finset.mem_filter.mp hg2).left).right.left
    exact hne (h1.symm.trans h2)
  have hcard : monicIrredFactorCount F f = S.card := by
    unfold monicIrredFactorCount
    rw [hS_def]
    exact (Finset.card_biUnion hdisj).symm
  -- Step 2: characterize membership in `S` as monic irreducible divisors of `f`.
  have hS_mem : ∀ g : Polynomial F, g ∈ S ↔ g.Monic ∧ Irreducible g ∧ g ∣ f := fun g => by
    simp only [S, mem_monicIrredFactorSet_iff, hf.ne_zero, ne_eq, not_false_eq_true, true_and]
  -- Step 3: pairwise coprimality and squarefreeness identify `f` with `∏ g ∈ S, g`.
  have hP_mon : (∏ g ∈ S, g).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun g hg => ((hS_mem g).mp hg).left
  have hP_dvd : (∏ g ∈ S, g) ∣ f := by
    refine Finset.prod_dvd_of_coprime ?_ fun g hg => ((hS_mem g).mp hg).right.right
    intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨hm₁, hi₁, _⟩ := (hS_mem g₁).mp hg₁
    obtain ⟨hm₂, hi₂, _⟩ := (hS_mem g₂).mp hg₂
    exact isCoprime_of_monic_irreducible_ne hm₁ hi₁ hm₂ hi₂ hne
  have hfeq : f = ∏ g ∈ S, g :=
    eq_of_monic_dvd_squarefree_of_irred_dvd hf hP_mon hsq hP_dvd fun r hr_mon hr_irr hr_dvd_f =>
      Finset.dvd_prod_of_mem id ((hS_mem r).mpr ⟨hr_mon, hr_irr, hr_dvd_f⟩)
  exact
    { eq_prod := hfeq
      count_eq_card := hcard
      monic_of_mem := fun g hg => ((hS_mem g).mp hg).left
      irreducible_of_mem := fun g hg => ((hS_mem g).mp hg).right.left
      one_le_natDegree_of_mem := fun g hg => ((hS_mem g).mp hg).right.left.natDegree_pos
      dvd_of_mem := fun g hg => ((hS_mem g).mp hg).right.right }

/-- A monic irreducible polynomial over a finite field has `monicIrredFactorCount F f = 1`. -/
private theorem monicIrredFactorCount_of_monic_irreducible {f : Polynomial F}
    (hf : f.Monic) (hirr : Irreducible f) : monicIrredFactorCount F f = 1 := by
  classical
  have hspec := squarefree_eq_prod_monicIrredFactors F hf hirr.squarefree
  have hS_eq : monicIrredFactorSet F f = {f} := by
    ext g
    simp only [Finset.mem_singleton]
    constructor
    · intro hg
      obtain ⟨u, hu⟩ := hspec.dvd_of_mem g hg
      rcases hirr.isUnit_or_isUnit hu with hgu | huu
      · exact absurd hgu (hspec.irreducible_of_mem g hg).not_isUnit
      · exact Polynomial.eq_of_monic_of_associated (hspec.monic_of_mem g hg) hf
          ⟨huu.unit, hu.symm⟩
    · intro hgf
      subst hgf
      exact (mem_monicIrredFactorSet_iff F).mpr ⟨hf.ne_zero, hf, hirr, dvd_refl g⟩
  rw [hspec.count_eq_card, hS_eq, Finset.card_singleton]

/-- An irreducible polynomial over a finite field has `monicIrredFactorCount F f = 1`. -/
theorem monicIrredFactorCount_of_irreducible {f : Polynomial F}
    (hirr : Irreducible f) : monicIrredFactorCount F f = 1 := by
  classical
  have hf_ne : f ≠ 0 := hirr.ne_zero
  have hu : f.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
  have hu_unit : IsUnit (Polynomial.C f.leadingCoeff⁻¹) := Polynomial.isUnit_C.mpr (Ne.isUnit hu)
  let g : Polynomial F := Polynomial.C f.leadingCoeff⁻¹ * f
  have hg_mon : g.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf_ne))
  have hg_irr : Irreducible g :=
    (Associated.irreducible_iff ⟨hu_unit.unit, mul_comm f _⟩).mp hirr
  have hdeg : g.natDegree = f.natDegree := Polynomial.natDegree_C_mul hu
  have heq : monicIrredFactorCount F f = monicIrredFactorCount F g := by
    unfold monicIrredFactorCount
    rw [hdeg]
    refine Finset.sum_congr rfl fun d _ => congrArg Finset.card ?_
    ext q
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hq
    obtain ⟨hq_mon, _, hq_irr⟩ := (mem_monicIrredOfDeg_iff F d q).mp hq
    have hq_dpos : 1 ≤ q.natDegree := hq_irr.natDegree_pos
    rw [forall_coeff_modByMonic_eq_zero_iff_dvd hq_mon hq_dpos,
      forall_coeff_modByMonic_eq_zero_iff_dvd hq_mon hq_dpos]
    exact hu_unit.dvd_mul_left.symm
  rw [heq]
  exact monicIrredFactorCount_of_monic_irreducible F hg_mon hg_irr

end MonicIrredFactors

end Cslib.FieldTheory.OreStickelberger
