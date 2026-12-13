/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.RegularSyndrome
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Density
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-!
# Exact core of the syndrome-to-regular-syndrome reduction

The SD-in-the-Head v3 reduction first permutes the columns of a parity-check matrix, restricts
the resulting instance to fewer rows, invokes a regular-syndrome solver, validates the returned
word against the full permuted matrix, and finally applies the inverse coordinate permutation.
This module formalizes that deterministic core and the exact probability that a uniformly
permuted fixed-weight support becomes regular [SDitH2026, Section 5.1, pp. 42--43].

The source next estimates the probability that the truncated instance has a unique regular
solution heuristically. No such estimate, and in particular no `exp (-1 / theta)` factor, is a
result of this module.

## Main definitions

* `Cslib.Code.permuteWord`, `Cslib.Code.permuteColumns`, `Cslib.Code.unpermuteWord`: coordinated
  reindexing of a word and parity-check matrix and its inverse.
* `Cslib.Code.restrictRows`, `Cslib.Code.restrictSyndrome`,
  `Cslib.Code.restrictedPermutedMatrix`: restriction to the retained checks.
* `Cslib.Code.sdToRsdPermutationCore`: the source reduction's deterministic solver wrapper.
* `Cslib.Code.regularCombinations`: the fixed-cardinality supports with one position per chunk.
* `Cslib.Code.supportCombination`: the support of a weight-`chunks` binary word as a combination.

## Main results

* `Cslib.Code.syndrome_permuteColumns_permuteWord`: column permutation preserves the syndrome.
* `Cslib.Code.hammingNorm_permuteWord`: coordinate permutation preserves Hamming weight.
* `Cslib.Code.IsRegularSyndromeSolution.restrictRows`: a full regular-syndrome solution remains a
  solution after retaining fewer checks.
* `Cslib.Code.sdToRsdPermutationCore_sound`: every accepted wrapper output has the requested
  syndrome and Hamming weight.
* `Cslib.Code.sdToRsdPermutationCore_eq_some_of_unique`: uniqueness of the truncated regular
  solution makes a successful solver output pass the full validation.
* `Cslib.Code.dens_permute_mem_regularCombinations`, `Cslib.Code.dens_permuteWord_isRegular`: the
  exact regularization probability is `chunkSize ^ chunks / Nat.choose (chunks * chunkSize) chunks`.

## References

* [*The Syndrome Decoding in the Head Signature Scheme*, v3.0, Section 2.2 pp. 7--8 and
  Section 5.1 pp. 42--43][SDitH2026]
-/

public section

open scoped Pointwise

namespace Cslib.Code

open Finset Matrix

/-- Reindex a word so that its old coordinate `i` moves to the new coordinate `sigma i`. -/
@[expose]
def permuteWord {ι R : Type*} (sigma : Equiv.Perm ι) (x : ι → R) : ι → R :=
  x ∘ sigma.symm

/-- Apply the same coordinate permutation to the columns of a matrix. -/
@[expose]
def permuteColumns {κ ι R : Type*} (sigma : Equiv.Perm ι) (H : Matrix κ ι R) :
    Matrix κ ι R :=
  H.submatrix id sigma.symm

/-- Undo the coordinate permutation on a returned word. -/
@[expose]
def unpermuteWord {ι R : Type*} (sigma : Equiv.Perm ι) (x : ι → R) : ι → R :=
  x ∘ sigma

/-- Unpermuting a permuted word recovers the original word. -/
@[simp]
theorem unpermuteWord_permuteWord {ι R : Type*} (sigma : Equiv.Perm ι) (x : ι → R) :
    unpermuteWord sigma (permuteWord sigma x) = x := by
  funext i
  simp [unpermuteWord, permuteWord]

/-- Permuting an unpermuted word recovers the input word. -/
@[simp]
theorem permuteWord_unpermuteWord {ι R : Type*} (sigma : Equiv.Perm ι) (x : ι → R) :
    permuteWord sigma (unpermuteWord sigma x) = x := by
  funext i
  simp [unpermuteWord, permuteWord]

/-- Permuting columns by `sigma.symm` undoes permuting them by `sigma`. -/
@[simp]
theorem permuteColumns_symm_permuteColumns {κ ι R : Type*}
    (sigma : Equiv.Perm ι) (H : Matrix κ ι R) :
    permuteColumns sigma.symm (permuteColumns sigma H) = H := by
  ext i j
  simp [permuteColumns]

/-- Permuting columns by `sigma` undoes permuting them by `sigma.symm`. -/
@[simp]
theorem permuteColumns_permuteColumns_symm {κ ι R : Type*}
    (sigma : Equiv.Perm ι) (H : Matrix κ ι R) :
    permuteColumns sigma (permuteColumns sigma.symm H) = H := by
  ext i j
  simp [permuteColumns]

/-- Permuting both a word and the columns of its parity-check matrix preserves its syndrome. -/
theorem syndrome_permuteColumns_permuteWord {κ ι R : Type*} [Fintype ι] [CommRing R]
    (sigma : Equiv.Perm ι) (H : Matrix κ ι R) (x : ι → R) :
    syndrome (permuteColumns sigma H) (permuteWord sigma x) = syndrome H x := by
  rw [syndrome_eq, syndrome_eq]
  simpa [permuteColumns, permuteWord, Function.comp_def] using
    submatrix_mulVec_equiv H (permuteWord sigma x) id sigma.symm

/-- A coordinate permutation preserves Hamming weight. -/
theorem hammingNorm_permuteWord {ι R : Type*} [Fintype ι] [DecidableEq R] [Zero R]
    (sigma : Equiv.Perm ι) (x : ι → R) :
    hammingNorm (permuteWord sigma x) = hammingNorm x := by
  classical
  let e :
      {i : ι // permuteWord sigma x i ≠ 0} ≃ {i : ι // x i ≠ 0} :=
    { toFun := fun i => ⟨sigma.symm i, i.property⟩
      invFun := fun i => ⟨sigma i, by simpa [permuteWord] using i.property⟩
      left_inv := fun i => by simp
      right_inv := fun i => by simp }
  rw [hammingNorm, ← Fintype.card_subtype, hammingNorm, ← Fintype.card_subtype]
  exact Fintype.card_congr e

/-- Keep only the checks selected by `rows`. -/
@[expose]
def restrictRows {κ' κ ι R : Type*} (rows : κ' ↪ κ) (H : Matrix κ ι R) :
    Matrix κ' ι R :=
  H.submatrix rows id

/-- Keep the syndrome coordinates selected by `rows`. -/
@[expose]
def restrictSyndrome {κ' κ R : Type*} (rows : κ' ↪ κ) (y : κ → R) : κ' → R :=
  y ∘ rows

/-- Restricting matrix rows and syndrome coordinates commutes with syndrome evaluation. -/
theorem syndrome_restrictRows {κ' κ ι R : Type*} [Fintype ι] [CommRing R]
    (rows : κ' ↪ κ) (H : Matrix κ ι R) (x : ι → R) :
    syndrome (restrictRows rows H) x = restrictSyndrome rows (syndrome H x) := by
  rw [syndrome_eq, syndrome_eq]
  simpa [restrictRows, restrictSyndrome, Function.comp_def] using
    submatrix_mulVec_equiv H x rows (Equiv.refl ι)

/-- A regular-syndrome solution remains a solution after retaining fewer parity checks. -/
theorem IsRegularSyndromeSolution.restrictRows
    {retainedChecks fullChecks chunks chunkSize : ℕ}
    (rows : Fin retainedChecks ↪ Fin fullChecks)
    {H : Matrix (Fin fullChecks) (Fin chunks × Fin chunkSize) Bool}
    {y : Fin fullChecks → Bool} {x : Fin chunks × Fin chunkSize → Bool}
    (hx : IsRegularSyndromeSolution H y x) :
    IsRegularSyndromeSolution (restrictRows rows H) (restrictSyndrome rows y) x := by
  refine ⟨hx.1, ?_⟩
  rw [syndrome_restrictRows, hx.2]

/-- The retained instance given to the regular-syndrome solver. -/
@[expose]
def restrictedPermutedMatrix {retainedChecks fullChecks : ℕ} {ι : Type*}
    (rows : Fin retainedChecks ↪ Fin fullChecks) (sigma : Equiv.Perm ι)
    (H : Matrix (Fin fullChecks) ι Bool) : Matrix (Fin retainedChecks) ι Bool :=
  restrictRows rows (permuteColumns sigma H)

/-- The source reduction's deterministic wrapper around one regular-syndrome solver call.

The solver is intentionally an explicit argument. Because candidate words are represented on the
unrestricted type `Fin chunks × Fin chunkSize → Bool`, the wrapper validates both regularity and
the full permuted syndrome (`IsRegularSyndromeSolution (permuteColumns sigma H) y xHat`) before
inverting `sigma`. This finite relation-level definition does not assign the solver a distribution,
success probability, running time, or program-description size. -/
@[expose]
def sdToRsdPermutationCore {retainedChecks fullChecks chunks chunkSize : ℕ}
    (rows : Fin retainedChecks ↪ Fin fullChecks)
    (sigma : Equiv.Perm (Fin chunks × Fin chunkSize))
    (solver : Matrix (Fin retainedChecks) (Fin chunks × Fin chunkSize) Bool →
      (Fin retainedChecks → Bool) →
      Option (Fin chunks × Fin chunkSize → Bool))
    (H : Matrix (Fin fullChecks) (Fin chunks × Fin chunkSize) Bool)
    (y : Fin fullChecks → Bool) :
    Option (Fin chunks × Fin chunkSize → Bool) :=
  match solver (restrictedPermutedMatrix rows sigma H) (restrictSyndrome rows y) with
  | none => none
  | some xHat =>
      if IsRegularSyndromeSolution (permuteColumns sigma H) y xHat then
        some (unpermuteWord sigma xHat)
      else
        none

/-- Every output accepted by `sdToRsdPermutationCore` is a standard syndrome solution of Hamming
weight `chunks` for the original instance `(H, y)`. -/
theorem sdToRsdPermutationCore_sound {retainedChecks fullChecks chunks chunkSize : ℕ}
    (rows : Fin retainedChecks ↪ Fin fullChecks)
    (sigma : Equiv.Perm (Fin chunks × Fin chunkSize))
    (solver : Matrix (Fin retainedChecks) (Fin chunks × Fin chunkSize) Bool →
      (Fin retainedChecks → Bool) →
      Option (Fin chunks × Fin chunkSize → Bool))
    (H : Matrix (Fin fullChecks) (Fin chunks × Fin chunkSize) Bool)
    (y : Fin fullChecks → Bool)
    (x : Fin chunks × Fin chunkSize → Bool)
    (hcore : sdToRsdPermutationCore rows sigma solver H y = some x) :
    hammingNorm x = chunks ∧ syndrome H x = y := by
  cases hrun : solver (restrictedPermutedMatrix rows sigma H) (restrictSyndrome rows y) with
  | none =>
    simp [sdToRsdPermutationCore, hrun] at hcore
  | some xHat =>
    simp only [sdToRsdPermutationCore, hrun] at hcore
    split at hcore
    · rename_i hfull
      simp only [Option.some.injEq] at hcore
      subst x
      constructor
      · have hweight := hammingNorm_permuteWord sigma (unpermuteWord sigma xHat)
        rw [permuteWord_unpermuteWord] at hweight
        exact hweight.symm.trans hfull.1.hammingNorm_eq
      · calc
          syndrome H (unpermuteWord sigma xHat) =
              syndrome (permuteColumns sigma H)
                (permuteWord sigma (unpermuteWord sigma xHat)) :=
            (syndrome_permuteColumns_permuteWord sigma H _).symm
          _ = syndrome (permuteColumns sigma H) xHat := by
            rw [permuteWord_unpermuteWord]
          _ = y := hfull.2
    · contradiction

/-- If the retained regular instance has a unique solution, a successful sound solver call
returns the permuted original solution, which passes the full validation. This is the exact step
immediately preceding the heuristic uniqueness estimate in the source. -/
theorem sdToRsdPermutationCore_eq_some_of_unique
    {retainedChecks fullChecks chunks chunkSize : ℕ}
    (rows : Fin retainedChecks ↪ Fin fullChecks)
    (sigma : Equiv.Perm (Fin chunks × Fin chunkSize))
    (solver : Matrix (Fin retainedChecks) (Fin chunks × Fin chunkSize) Bool →
      (Fin retainedChecks → Bool) →
      Option (Fin chunks × Fin chunkSize → Bool))
    (H : Matrix (Fin fullChecks) (Fin chunks × Fin chunkSize) Bool)
    (y : Fin fullChecks → Bool)
    (x xHat : Fin chunks × Fin chunkSize → Bool)
    (hxSyndrome : syndrome H x = y)
    (hxRegular : IsRegularWord (permuteWord sigma x))
    (hsolver : solver (restrictedPermutedMatrix rows sigma H) (restrictSyndrome rows y) =
      some xHat)
    (hxHat : IsRegularSyndromeSolution (restrictedPermutedMatrix rows sigma H)
      (restrictSyndrome rows y) xHat)
    (hunique : ∃! z, IsRegularSyndromeSolution (restrictedPermutedMatrix rows sigma H)
      (restrictSyndrome rows y) z) :
    sdToRsdPermutationCore rows sigma solver H y = some x := by
  have hxPermuted : IsRegularSyndromeSolution (permuteColumns sigma H) y (permuteWord sigma x) :=
    ⟨hxRegular, by rw [syndrome_permuteColumns_permuteWord, hxSyndrome]⟩
  have hxRetained : IsRegularSyndromeSolution (restrictedPermutedMatrix rows sigma H)
      (restrictSyndrome rows y) (permuteWord sigma x) :=
    hxPermuted.restrictRows rows
  have hxHatEq : xHat = permuteWord sigma x := hunique.unique hxHat hxRetained
  simp only [sdToRsdPermutationCore, hsolver, hxHatEq, hxPermuted, ↓reduceIte,
    unpermuteWord_permuteWord]

/-- The support of a Boolean word. -/
private def boolSupport {ι : Type*} [Fintype ι] (x : ι → Bool) : Finset ι :=
  Finset.univ.filter fun i => x i = true

private theorem card_boolSupport {ι : Type*} [Fintype ι] (x : ι → Bool) :
    (boolSupport x).card = hammingNorm x := by
  rw [hammingNorm]
  apply congrArg Finset.card
  ext i
  simp only [boolSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  cases x i <;> simp

private theorem boolSupport_injective {ι : Type*} [Fintype ι] :
    Function.Injective (boolSupport : (ι → Bool) → Finset ι) := by
  intro x z h
  funext i
  have hi : (x i = true) = (z i = true) := by
    apply propext
    simpa [boolSupport] using Finset.ext_iff.mp h i
  cases hxi : x i <;> cases hzi : z i <;> simp_all

/-- The support containing the selected position in every regular chunk. -/
private def regularSupport {chunks chunkSize : ℕ} (positions : Fin chunks → Fin chunkSize) :
    Finset (Fin chunks × Fin chunkSize) :=
  boolSupport (regularWord positions)

private theorem card_regularSupport {chunks chunkSize : ℕ}
    (positions : Fin chunks → Fin chunkSize) :
    (regularSupport positions).card = chunks := by
  rw [regularSupport, card_boolSupport, hammingNorm_regularWord]

/-- A regular support as a fixed-cardinality combination. -/
private def regularCombination {chunks chunkSize : ℕ} (positions : Fin chunks → Fin chunkSize) :
    Set.powersetCard (Fin chunks × Fin chunkSize) chunks :=
  ⟨regularSupport positions, card_regularSupport positions⟩

private theorem regularCombination_injective {chunks chunkSize : ℕ} :
    Function.Injective (regularCombination :
      (Fin chunks → Fin chunkSize) → Set.powersetCard (Fin chunks × Fin chunkSize) chunks) := by
  intro positions positions' h
  have hsupport : regularSupport positions = regularSupport positions' := congrArg Subtype.val h
  exact regularWord_injective (boolSupport_injective hsupport)

/-- All fixed-cardinality supports containing exactly one coordinate from every chunk. -/
def regularCombinations (chunks chunkSize : ℕ) :
    Finset (Set.powersetCard (Fin chunks × Fin chunkSize) chunks) :=
  Finset.univ.map ⟨regularCombination, regularCombination_injective⟩

/-- There are exactly `chunkSize ^ chunks` regular combinations. -/
@[simp]
theorem card_regularCombinations (chunks chunkSize : ℕ) :
    (regularCombinations chunks chunkSize).card = chunkSize ^ chunks := by
  simp [regularCombinations]

/-- A combination is regular iff its underlying finset is the support of a regular word. -/
theorem mem_regularCombinations_iff {chunks chunkSize : ℕ}
    (s : Set.powersetCard (Fin chunks × Fin chunkSize) chunks) :
    s ∈ regularCombinations chunks chunkSize ↔
      ∃ positions : Fin chunks → Fin chunkSize,
        ∀ p : Fin chunks × Fin chunkSize, p ∈ (s : Finset _) ↔ p.2 = positions p.1 := by
  rw [regularCombinations, Finset.mem_map]
  constructor
  · rintro ⟨positions, _, rfl⟩
    refine ⟨positions, fun p => ?_⟩
    simp only [Function.Embedding.coeFn_mk, regularCombination, regularSupport, boolSupport,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact regularWord_eq_true_iff
  · rintro ⟨positions, hs⟩
    refine ⟨positions, Finset.mem_univ _, Subtype.ext ?_⟩
    ext p
    simp only [Function.Embedding.coeFn_mk, regularCombination, regularSupport, boolSupport,
      Finset.mem_filter, Finset.mem_univ, true_and, hs p]
    exact regularWord_eq_true_iff

/-- Regard the support of a word of weight `chunks` as a fixed-cardinality combination. -/
def supportCombination {chunks chunkSize : ℕ} (x : Fin chunks × Fin chunkSize → Bool)
    (hx : hammingNorm x = chunks) :
    Set.powersetCard (Fin chunks × Fin chunkSize) chunks :=
  ⟨boolSupport x, by change (boolSupport x).card = chunks; rw [card_boolSupport, hx]⟩

/-- A coordinate lies in `supportCombination x hx` iff `x` is `true` there. -/
@[simp]
theorem mem_supportCombination_iff {chunks chunkSize : ℕ}
    (x : Fin chunks × Fin chunkSize → Bool) (hx : hammingNorm x = chunks)
    (p : Fin chunks × Fin chunkSize) :
    p ∈ (supportCombination x hx : Finset _) ↔ x p = true := by
  simp [supportCombination, boolSupport]

/-- Membership among regular combinations is exactly the existing regular-word predicate. -/
theorem supportCombination_mem_regularCombinations_iff {chunks chunkSize : ℕ}
    (x : Fin chunks × Fin chunkSize → Bool) (hx : hammingNorm x = chunks) :
    supportCombination x hx ∈ regularCombinations chunks chunkSize ↔ IsRegularWord x := by
  constructor
  · intro h
    rw [regularCombinations, Finset.mem_map] at h
    obtain ⟨positions, _, hpositions⟩ := h
    have hsupport : boolSupport x = regularSupport positions :=
      congrArg Subtype.val hpositions.symm
    have hword : x = regularWord positions := boolSupport_injective hsupport
    rw [hword]
    exact isRegular_regularWord positions
  · intro hxRegular
    rw [isRegularWord_iff_exists_positions] at hxRegular
    obtain ⟨positions, rfl⟩ := hxRegular
    rw [regularCombinations, Finset.mem_map]
    exact ⟨positions, Finset.mem_univ _, Subtype.ext rfl⟩

private theorem card_filter_smul_mem_mul_card {G X : Type*} [Group G] [Fintype G]
    [Fintype X] [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X]
    (x : X) (T : Finset X) :
    (Finset.univ.filter fun g : G => g • x ∈ T).card * Fintype.card X =
      T.card * Fintype.card G := by
  classical
  let fiber : X → Finset G := fun y => Finset.univ.filter fun g => g • x = y
  have hfiber : ∀ y : X, (fiber y).card = (fiber x).card := by
    intro y
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x y
    refine Finset.card_nbij' (fun h => g⁻¹ * h) (fun h => g * h) ?_ ?_ ?_ ?_
    · intro h hh
      simp only [fiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      rw [mul_smul, hh, ← hg, inv_smul_smul]
    · intro h hh
      simp only [fiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      rw [mul_smul, hh, hg]
    · intro h _
      simp
    · intro h _
      simp
  have hdisjoint : Set.PairwiseDisjoint (Finset.univ : Finset X) fiber := by
    intro y _ z _ hyz
    refine Finset.disjoint_left.2 fun g hgy hgz => ?_
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hgy hgz
    exact hyz (hgy.symm.trans hgz)
  have hcover : (Finset.univ : Finset G) = Finset.univ.biUnion fiber := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_biUnion, true_iff]
    exact ⟨g • x, trivial, by simp [fiber]⟩
  have hevent : (Finset.univ.filter fun g : G => g • x ∈ T) = T.biUnion fiber := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hg
      exact ⟨g • x, hg, by simp [fiber]⟩
    · rintro ⟨y, hyT, hgy⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hgy
      simpa [hgy] using hyT
  have heventCard : (Finset.univ.filter fun g : G => g • x ∈ T).card =
      T.card * (fiber x).card := by
    rw [hevent, Finset.card_biUnion (hdisjoint.subset (Finset.subset_univ T))]
    simp_rw [hfiber]
    rw [Finset.sum_const, smul_eq_mul]
  have htotalCard : Fintype.card G = Fintype.card X * (fiber x).card := by
    rw [← Finset.card_univ, hcover, Finset.card_biUnion hdisjoint]
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [heventCard, htotalCard]
  ac_rfl

private theorem dens_filter_smul_mem {G X : Type*} [Group G] [Fintype G]
    [Fintype X] [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X]
    (x : X) (T : Finset X) :
    Finset.dens (Finset.univ.filter fun g : G => g • x ∈ T) = Finset.dens T := by
  have : Nonempty X := ⟨x⟩
  rw [Finset.dens_eq_card_div_card, Finset.dens_eq_card_div_card]
  apply (div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
    (by exact_mod_cast Fintype.card_ne_zero)).2
  exact_mod_cast card_filter_smul_mem_mul_card (G := G) x T

/-- A uniform coordinate permutation sends any fixed `chunks`-element support to a regular
support with exact probability `chunkSize ^ chunks / choose (chunks * chunkSize) chunks`. -/
theorem dens_permute_mem_regularCombinations {chunks chunkSize : ℕ}
    (support : Set.powersetCard (Fin chunks × Fin chunkSize) chunks) :
    Finset.dens {sigma : Equiv.Perm (Fin chunks × Fin chunkSize) |
      sigma • support ∈ regularCombinations chunks chunkSize} =
      (chunkSize ^ chunks : ℚ≥0) / Nat.choose (chunks * chunkSize) chunks := by
  have := Set.powersetCard.isPretransitive (α := Fin chunks × Fin chunkSize) (n := chunks)
  rw [dens_filter_smul_mem support (regularCombinations chunks chunkSize),
    Finset.dens_eq_card_div_card, card_regularCombinations, Nat.cast_pow]
  congr 1
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_prod]
  simp

/-- Permuting a word permutes its support by the same action. -/
theorem supportCombination_permuteWord {chunks chunkSize : ℕ}
    (sigma : Equiv.Perm (Fin chunks × Fin chunkSize))
    (x : Fin chunks × Fin chunkSize → Bool) (hx : hammingNorm x = chunks) :
    supportCombination (permuteWord sigma x) ((hammingNorm_permuteWord sigma x).trans hx) =
      sigma • supportCombination x hx := by
  apply Subtype.ext
  ext p
  rw [Set.powersetCard.coe_smul, Finset.mem_smul_finset]
  simp only [mem_supportCombination_iff, permuteWord, Function.comp_apply]
  constructor
  · intro hp
    exact ⟨sigma.symm p, hp, by simp⟩
  · rintro ⟨q, hq, hqp⟩
    have hqeq : q = sigma.symm p := by
      rw [← hqp]
      simp
    rw [← hqeq]
    exact hq

/-- Exact source regularization factor for a fixed binary word of weight `chunks` under a
uniform coordinate permutation. -/
theorem dens_permuteWord_isRegular {chunks chunkSize : ℕ}
    (x : Fin chunks × Fin chunkSize → Bool) (hx : hammingNorm x = chunks) :
    Finset.dens {sigma : Equiv.Perm (Fin chunks × Fin chunkSize) |
      IsRegularWord (permuteWord sigma x)} =
      (chunkSize ^ chunks : ℚ≥0) / Nat.choose (chunks * chunkSize) chunks := by
  rw [← dens_permute_mem_regularCombinations (supportCombination x hx)]
  congr 1
  ext sigma
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rw [← supportCombination_permuteWord sigma x hx,
    supportCombination_mem_regularCombinations_iff]

end Cslib.Code
