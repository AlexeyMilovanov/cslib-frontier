/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PermutationOracle

/-!
# Subset-Preimage Definitions and Distributional Oracle Predicates

Core definitions for the in-place permutation subset-preimage verification problem
following [Fefferman and Kimmel][FeffermanKimmel2018]:

* `halfZero n`: strings in `{0, 1}^n` with bit `0` equal to `false`.
* `targetPrefix n`: strings in `{0, 1}^n` whose first `n / 2` bits are `false`, of size
  `2 ^ (n - n / 2)`.
* `preimageSet σ`: the preimage `σ⁻¹(targetPrefix n)` of an in-place permutation `σ`.
* `IsYesPreimagePerm σ` and `IsNoPreimagePerm σ`: single-permutation YES/NO predicates.
* `IsSharedYesPreimage S perms`: named structure certifying that every permutation in `perms`
  shares the same preimage subset `S ⊆ halfZero n` of size `2 ^ (n - n / 2)`.
* `IsYesDistPermAt`, `IsNoDistPermAt`, `IsPreimageDistOracle`, and `permPreimageLanguage`:
  distributional oracle predicates and the unary subset-preimage language.

## Main definitions

* `Cslib.Quantum.halfZero`, `Cslib.Quantum.targetPrefix`, `Cslib.Quantum.preimageSet`:
  subset-preimage sets.
* `Cslib.Quantum.IsYesPreimagePerm`, `Cslib.Quantum.IsNoPreimagePerm`,
  `Cslib.Quantum.IsSharedYesPreimage`: YES/NO predicates on permutations and permutation ensembles.
* `Cslib.Quantum.IsYesDistPermAt`, `Cslib.Quantum.IsNoDistPermAt`,
  `Cslib.Quantum.IsPreimageDistOracle`, `Cslib.Quantum.permPreimageLanguage`:
  distributional oracle predicates and unary language.

## Main results

* `Cslib.Quantum.card_targetPrefix`, `Cslib.Quantum.card_preimageSet`: exact subset cardinalities.
* `Cslib.Quantum.not_isYes_and_isNo`, `Cslib.Quantum.not_isYesDistPermAt_and_isNoDistPermAt`:
  disjointness of YES and NO instances.
* `Cslib.Quantum.isYesPreimagePerm_refl`, `Cslib.Quantum.isNoPreimagePerm_bitFlip0`,
  `Cslib.Quantum.isSharedYesPreimage_singleton_refl`: canonical YES/NO witness instances.

## Implementation notes

We package the three YES-ensemble conditions into the `Prop`-valued structure
`IsSharedYesPreimage` so both the QMA upper bound (`QMAUpperBound.lean`) and the QCMA lower
bound (`QCMALowerBound.lean`), as well as the diagonalization (`PermutationSeparation.lean`),
refer to the fields by name rather than nested conjunction projections.

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### Subset-preimage sets and cardinalities -/

/-- The first half of `{0,1}^n`: strings whose bit `0` is `false`. -/
@[expose] def halfZero (n : ℕ) : Finset (Fin n → Bool) :=
  univ.filter fun x => ∀ h : 0 < n, x ⟨0, h⟩ = false

/-- The prefix target subset `{y : Fin n → Bool | ∀ i < n / 2, y i = false}` of size
`2 ^ (n - n / 2)`. -/
@[expose] def targetPrefix (n : ℕ) : Finset (Fin n → Bool) :=
  univ.filter fun y => ∀ i : Fin n, i.val < n / 2 → y i = false

/-- Equivalence between `targetPrefix n` and `Fin (n - n / 2) → Bool` via the trailing
`n - n / 2` coordinates. -/
@[expose] def targetPrefixEquiv (n : ℕ) :
    {y : Fin n → Bool // y ∈ targetPrefix n} ≃ (Fin (n - n / 2) → Bool) where
  toFun y j := y.val ⟨n / 2 + j.val, by omega⟩
  invFun v :=
    ⟨fun i => if h : i.val < n / 2 then false else v ⟨i.val - n / 2, by omega⟩, by
      simp only [targetPrefix, mem_filter, mem_univ, true_and]
      intro i hi
      simp only [hi, ↓reduceDIte]⟩
  left_inv y := by
    apply Subtype.ext
    funext i
    have hy := (mem_filter.mp y.property).2
    by_cases hi : i.val < n / 2
    · simp only [hi, ↓reduceDIte, hy i hi]
    · simp only [hi, ↓reduceDIte]
      exact congrArg y.val (Fin.ext (by
        dsimp only
        omega))
  right_inv v := by
    funext j
    have hnot : ¬(n / 2 + j.val < n / 2) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

@[simp] theorem card_targetPrefix (n : ℕ) : (targetPrefix n).card = 2 ^ (n - n / 2) := by
  rw [← Fintype.card_coe, Fintype.card_congr (targetPrefixEquiv n), Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

section Permutations

variable {n : ℕ}

/-- The preimage `σ⁻¹(targetPrefix n)` of a permutation `σ : Equiv.Perm (Fin n → Bool)`. -/
@[expose] def preimageSet (σ : Equiv.Perm (Fin n → Bool)) : Finset (Fin n → Bool) :=
  (targetPrefix n).map σ.symm.toEmbedding

@[simp] theorem mem_preimageSet (σ : Equiv.Perm (Fin n → Bool)) (x : Fin n → Bool) :
    x ∈ preimageSet σ ↔ σ x ∈ targetPrefix n := by
  simp only [preimageSet, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [Equiv.apply_symm_apply] using hy
  · intro h
    exact ⟨σ x, h, σ.symm_apply_apply x⟩

@[simp] theorem card_preimageSet (σ : Equiv.Perm (Fin n → Bool)) :
    (preimageSet σ).card = 2 ^ (n - n / 2) := by
  rw [preimageSet, card_map, card_targetPrefix]

/-! ### YES and NO permutation predicates -/

/-- **YES permutation**: every preimage of `targetPrefix n` lies in `halfZero n`. -/
@[expose] def IsYesPreimagePerm (σ : Equiv.Perm (Fin n → Bool)) : Prop :=
  preimageSet σ ⊆ halfZero n

/-- **NO permutation**: at most `1 / 4` of the preimage of `targetPrefix n` lies in `halfZero n`. -/
@[expose] def IsNoPreimagePerm (σ : Equiv.Perm (Fin n → Bool)) : Prop :=
  4 * (preimageSet σ ∩ halfZero n).card ≤ (targetPrefix n).card

theorem not_isYes_and_isNo {σ : Equiv.Perm (Fin n → Bool)}
    (hy : IsYesPreimagePerm σ) (hn : IsNoPreimagePerm σ) : False := by
  have hinter : preimageSet σ ∩ halfZero n = preimageSet σ := Finset.inter_eq_left.mpr hy
  unfold IsNoPreimagePerm at hn
  rw [hinter, card_preimageSet, card_targetPrefix] at hn
  have hpos : 0 < 2 ^ (n - n / 2) := Nat.two_pow_pos _
  omega

/-- Bit-0 flip permutation `x ↦ update x 0 (!x 0)` (identity for `n = 0`). -/
@[expose] def bitFlip0 (n : ℕ) : Equiv.Perm (Fin n → Bool) :=
  if h : 0 < n then
    Function.Involutive.toPerm (fun x => Function.update x ⟨0, h⟩ (!x ⟨0, h⟩)) (fun x => by
      funext i
      by_cases hi : i = ⟨0, h⟩
      · subst hi
        simp
      · simp [Function.update_of_ne hi])
  else Equiv.refl _

theorem isYesPreimagePerm_refl (hn : 2 ≤ n) :
    IsYesPreimagePerm (Equiv.refl (Fin n → Bool)) := by
  intro x hx
  rw [mem_preimageSet, Equiv.refl_apply, targetPrefix, mem_filter] at hx
  rw [halfZero, mem_filter]
  exact ⟨mem_univ x, fun h0 => hx.2 ⟨0, h0⟩ (by
    dsimp only
    omega)⟩

theorem isNoPreimagePerm_bitFlip0 (hn : 2 ≤ n) : IsNoPreimagePerm (bitFlip0 n) := by
  have h0 : 0 < n := by omega
  have hemp : preimageSet (bitFlip0 n) ∩ halfZero n = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hx_pre, hx_half⟩ := mem_inter.mp hx
    rw [mem_preimageSet, targetPrefix, mem_filter] at hx_pre
    rw [halfZero, mem_filter] at hx_half
    have hbit : x ⟨0, h0⟩ = false := hx_half.2 h0
    have hflip : bitFlip0 n x ⟨0, h0⟩ = true := by
      simp only [bitFlip0, h0, ↓reduceDIte]
      change Function.update x ⟨0, h0⟩ (!x ⟨0, h0⟩) ⟨0, h0⟩ = true
      rw [Function.update_self, hbit]
      rfl
    have hfalse : bitFlip0 n x ⟨0, h0⟩ = false := hx_pre.2 ⟨0, h0⟩ (by
      dsimp only
      omega)
    rw [hflip] at hfalse
    cases hfalse
  rw [IsNoPreimagePerm, hemp, card_empty, mul_zero]
  exact Nat.zero_le _

/-! ### Distributional YES/NO oracle predicates and language -/

/-- A subset `S ⊆ halfZero n` of size `2 ^ (n - n / 2)` shared as `preimageSet σ` by every
permutation `σ ∈ perms`. -/
structure IsSharedYesPreimage (S : Finset (Fin n → Bool))
    (perms : Finset (Equiv.Perm (Fin n → Bool))) : Prop where
  /-- Every preimage string lies in the first half `halfZero n`. -/
  subset_halfZero : S ⊆ halfZero n
  /-- The shared preimage subset has cardinality `2 ^ (n - n / 2)`. -/
  card_eq : S.card = 2 ^ (n - n / 2)
  /-- Every permutation in `perms` maps `S` onto `targetPrefix n`. -/
  preimageSet_eq : ∀ σ ∈ perms, preimageSet σ = S

theorem isSharedYesPreimage_singleton_refl (hn : 2 ≤ n) :
    IsSharedYesPreimage (targetPrefix n) {Equiv.refl (Fin n → Bool)} where
  subset_halfZero := by
    have h := isYesPreimagePerm_refl hn
    simpa [IsYesPreimagePerm, preimageSet] using h
  card_eq := card_targetPrefix n
  preimageSet_eq σ hσ := by
    obtain rfl := Finset.mem_singleton.mp hσ
    ext z
    simp [mem_preimageSet]

end Permutations

/-- Distributional YES oracle at arity `n`: every permutation in `D.perms n` shares a single
preimage subset `S ⊆ halfZero n` of size `2 ^ (n - n / 2)`. -/
@[expose] def IsYesDistPermAt (D : DistPermOracle) (n : ℕ) : Prop :=
  ∃ S : Finset (Fin n → Bool), IsSharedYesPreimage S (D.perms n)

/-- Distributional NO oracle at arity `n`: every permutation in `D.perms n` is a NO permutation. -/
@[expose] def IsNoDistPermAt (D : DistPermOracle) (n : ℕ) : Prop :=
  ∀ σ ∈ D.perms n, IsNoPreimagePerm σ

theorem not_isYesDistPermAt_and_isNoDistPermAt {D : DistPermOracle} {n : ℕ}
    (hy : IsYesDistPermAt D n) (hn : IsNoDistPermAt D n) : False := by
  obtain ⟨σ, hσ⟩ := D.nonempty n
  obtain ⟨S, hS⟩ := hy
  have hYes : IsYesPreimagePerm σ := by
    rw [IsYesPreimagePerm, hS.preimageSet_eq σ hσ]
    exact hS.subset_halfZero
  exact not_isYes_and_isNo hYes (hn σ hσ)

/-- A `DistPermOracle` is **preimage-structured** when every arity `n ≥ 6` is either a
distributional YES oracle or a distributional NO oracle. -/
@[expose] def IsPreimageDistOracle (D : DistPermOracle) : Prop :=
  ∀ n : ℕ, 6 ≤ n → IsYesDistPermAt D n ∨ IsNoDistPermAt D n

/-- The **unary subset-preimage language** of a distributional in-place permutation oracle:
`1^n ∈ permPreimageLanguage D` iff `n ≥ 6` and `IsYesDistPermAt D n`. -/
@[expose] def permPreimageLanguage (D : DistPermOracle) : Set (List Bool) :=
  {x | ∃ n : ℕ, 6 ≤ n ∧ x = List.replicate n true ∧ IsYesDistPermAt D n}

end Cslib.Quantum
