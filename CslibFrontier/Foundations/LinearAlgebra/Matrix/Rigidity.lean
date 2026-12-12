/-
Copyright (c) 2026 Samuel Schlesinger, Shengye Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Shengye Tao
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Data.MvPolynomial.ConsecutiveLayers
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Matrix rigidity

The *rigidity* `Matrix.rigidity A r` of a matrix `A` over a field is the least number of entries
of `A` that must be changed to bring its rank down to *at most* `r`: the Hamming distance from `A`
to the set of matrices of rank at most `r`. This is [Lokam2009], Definition 2.1,
`R_A(r) = min {|C| : rank (A + C) ≤ r}`, where `|C|` is the number of nonzero entries of `C`. Here
`B = A + C` is the changed matrix, so `|C|` is the number of entries where `A` and `B` differ
(`Matrix.diffCount`). The target is rank at most `r`, as in [Lokam2009], not rank exactly `r`.
Valiant introduced rigidity [Valiant1977] to prove lower bounds on linear circuits: highly rigid
matrices have no linear circuits of linear size and logarithmic depth
(`Cslib.Circuits.Circuit.Computes.rigidity_le`).

Changing one entry changes the rank by at most one, so `A` must lose `rank A - r` rank and every
matrix needs at least `rank A - r` changes (`Matrix.rank_sub_le_rigidity`). For the identity matrix
of size `n` this is exact: `rigidity 1 r = n - r` (`Matrix.rigidity_one`). Conversely, when
`r ≤ rank A`, choosing an invertible `r × r` submatrix and replacing the complementary
`(|m| - r) × (|n| - r)` block by the Schur-complement product of the bordering blocks brings the
rank down to `r`, so `A.rigidity r ≤ (|m| - r) (|n| - r)` (`Matrix.rigidity_le_mul_sub`, and
`(|n| - r) ^ 2` for square matrices in `Matrix.rigidity_le_sq_sub`; [Lokam2009], §2.1, p. 11).

## Main definitions

* `Matrix.diffCount A B`: the number of entries where `A` and `B` differ.
* `Matrix.rigidity A r`: the least `diffCount A B` over matrices `B` of rank at most `r`.

## Main results

* `Matrix.rigidity_le`: a matrix `B` of rank at most `r` bounds the rigidity by `diffCount A B`.
* `Matrix.exists_rigidity_eq`: some matrix of rank at most `r` attains the rigidity.
* `Matrix.rigidity_antitone`: rigidity decreases as the target rank grows.
* `Matrix.rigidity_eq_zero_iff`: rigidity is zero exactly when the rank is already at most `r`.
* `Matrix.rigidity_zero`: at target rank zero, rigidity counts the nonzero entries.
* `Matrix.rigidity_le_mul_sub`, `Matrix.rigidity_le_sq_sub`: every `m × n` matrix has rigidity at
  most `(|m| - r) (|n| - r)` (and `(|n| - r) ^ 2` when square).
* `Matrix.rank_le_diffCount_zero`: the rank is at most the number of nonzero entries.
* `Matrix.rank_sub_diffCount_le_rank`, `Matrix.rank_sub_le_rigidity`: each change lowers the rank
  by at most one, so every matrix needs at least `rank A - r` changes.
* `Matrix.rigidity_one`: the identity matrix of size `n` has rigidity `n - r`.
* `Cslib.card_off_band_row`, `Cslib.card_off_band_pair`: exact finite tail counts for Boolean
  support overlaps off an interpolation band.
* `Cslib.exists_low_rank_eq_walsh_on_band`: low-rank matrix agreeing with Walsh–Hadamard signs
  on `t` consecutive overlap sizes ([AlmanWilliams2017], Lemmas 3.1–3.2).

## References

* [J. Alman and R. Williams, *Probabilistic Rank and Matrix Rigidity*,
  Lemmas 3.1–3.2][AlmanWilliams2017]
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009], Definition 2.1 and
  §2.1, p. 11
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

namespace Matrix

variable {m n K α : Type*}

/-- The number of entries where two finite matrices `A` and `B` differ (the Hamming distance on
`m × n`). Finiteness of `m` and `n` excludes the `Set.ncard = 0` junk value on infinite sets. -/
-- Finiteness restricts the public domain; `Set.ncard` itself does not require it.
@[nolint unusedArguments]
noncomputable def diffCount [Finite m] [Finite n] (A B : Matrix m n α) : ℕ :=
  {p : m × n | A p.1 p.2 ≠ B p.1 p.2}.ncard

theorem diffCount_comm [Finite m] [Finite n] (A B : Matrix m n α) :
    diffCount A B = diffCount B A := by
  simp only [diffCount, ne_comm]

@[simp] theorem diffCount_self [Finite m] [Finite n] (A : Matrix m n α) :
    diffCount A A = 0 := by
  simp [diffCount]

section FintypeCols

variable [Fintype n]

/-- Two matrices differ in at most all of their entries. -/
theorem diffCount_le_card [Fintype m] (A B : Matrix m n α) :
    diffCount A B ≤ Fintype.card m * Fintype.card n := by
  rw [diffCount, ← Fintype.card_prod, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

/-- For finite matrices, `diffCount` is the size of a filtered `Finset` of positions. -/
theorem diffCount_eq_card_filter [Fintype m] [DecidableEq α] (A B : Matrix m n α) :
    diffCount A B = (Finset.univ.filter fun p : m × n => A p.1 p.2 ≠ B p.1 p.2).card := by
  rw [diffCount, ← Set.ncard_coe_finset]
  exact congrArg Set.ncard (by ext p; simp)

/-- The number of differing entries is the sum over the rows of the number of differing entries
in each row. -/
theorem diffCount_eq_sum [Fintype m] [DecidableEq α] (A B : Matrix m n α) :
    diffCount A B = ∑ i, (Finset.univ.filter fun j => A i j ≠ B i j).card := by
  classical
  rw [diffCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
  simp [Finset.card_filter]

end FintypeCols

variable [Field K]

section FiniteMatrix

variable [Finite m] [Finite n]

/-- **Matrix rigidity** ([Lokam2009], Definition 2.1): the least number of entries of a finite
matrix `A` that must be changed to make its rank at most `r`. -/
noncomputable def rigidity (A : Matrix m n K) (r : ℕ) : ℕ :=
  sInf (diffCount A '' {B | B.rank ≤ r})

private theorem nonempty_rigiditySet (A : Matrix m n K) (r : ℕ) :
    (diffCount A '' {B : Matrix m n K | B.rank ≤ r}).Nonempty :=
  ⟨_, 0, by simp, rfl⟩

/-- A matrix `B` of rank at most `r` that differs from `A` in `diffCount A B` entries bounds the
rigidity of `A`. -/
theorem rigidity_le {A B : Matrix m n K} {r : ℕ} (hB : B.rank ≤ r) :
    A.rigidity r ≤ diffCount A B :=
  Nat.sInf_le ⟨B, hB, rfl⟩

/-- Some matrix of rank at most `r` differs from `A` in exactly `A.rigidity r` entries. -/
theorem exists_rigidity_eq (A : Matrix m n K) (r : ℕ) :
    ∃ B : Matrix m n K, B.rank ≤ r ∧ diffCount A B = A.rigidity r :=
  Nat.sInf_mem (nonempty_rigiditySet A r)

/-- `s ≤ A.rigidity r` exactly when every matrix of rank at most `r` differs from `A` in at least
`s` entries. -/
theorem le_rigidity_iff {A : Matrix m n K} {r s : ℕ} :
    s ≤ A.rigidity r ↔ ∀ B : Matrix m n K, B.rank ≤ r → s ≤ diffCount A B :=
  ⟨fun h _ hB => h.trans (rigidity_le hB),
    fun h =>
      let ⟨B, hB, hAB⟩ := exists_rigidity_eq A r
      hAB ▸ h B hB⟩

/-- Rigidity decreases as the target rank grows. -/
theorem rigidity_antitone (A : Matrix m n K) : Antitone A.rigidity := fun r _ hr =>
  let ⟨_, hB, hAB⟩ := exists_rigidity_eq A r
  hAB ▸ rigidity_le (hB.trans hr)

/-- At target rank zero, the rigidity is the number of nonzero entries. -/
theorem rigidity_zero (A : Matrix m n K) : A.rigidity 0 = diffCount A 0 :=
  let ⟨_, hB, hAB⟩ := exists_rigidity_eq A 0
  (rank_eq_zero_iff.1 (Nat.le_zero.1 hB) ▸ hAB).symm

/-- No changes are needed when the rank is already at most `r`. -/
theorem rigidity_eq_zero_iff {A : Matrix m n K} {r : ℕ} : A.rigidity r = 0 ↔ A.rank ≤ r := by
  refine ⟨fun h => ?_, fun h => Nat.eq_zero_of_le_zero ((rigidity_le h).trans_eq (by simp))⟩
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq A r
  rw [h, diffCount, Set.ncard_eq_zero] at hAB
  have hAB' : A = B := Matrix.ext fun i j => by_contra fun hij =>
    Set.eq_empty_iff_forall_notMem.1 hAB (i, j) hij
  exact hAB' ▸ hB

/-- The rank of a matrix is at most the number of its nonzero entries. -/
theorem rank_le_diffCount_zero (C : Matrix m n K) : C.rank ≤ diffCount C 0 := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  refine (rank_le_card_of_support_subset C
    ((Finset.univ.filter fun p : m × n => C p.1 p.2 ≠ 0).image Prod.fst) fun i hi => ?_).trans
    (Finset.card_image_le.trans_eq (diffCount_eq_card_filter C 0).symm)
  obtain ⟨j, hj⟩ : ∃ j, C i j ≠ 0 := by_contra fun h =>
    hi <| funext fun j => by_contra fun hj => h ⟨j, hj⟩
  exact Finset.mem_image.2 ⟨(i, j), by simpa using hj, rfl⟩

/-- **Each change lowers the rank by at most one**: the rank of `B` is at least the rank of `A`
minus the number of entries where they differ. -/
theorem rank_sub_diffCount_le_rank (A B : Matrix m n K) : A.rank - diffCount A B ≤ B.rank := by
  have h := Cslib.ForMathlib.Matrix.rank_add_le B (A - B)
  rw [add_sub_cancel] at h
  have : diffCount (A - B) 0 = diffCount A B :=
    congrArg Set.ncard (Set.ext fun _ => not_congr sub_eq_zero)
  have := rank_le_diffCount_zero (A - B)
  omega

/-- **Rigidity is at least the rank deficit**: at least `rank A - r` entries must be changed to
bring the rank of `A` down to `r`. -/
theorem rank_sub_le_rigidity (A : Matrix m n K) (r : ℕ) : A.rank - r ≤ A.rigidity r := by
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq A r
  have := rank_sub_diffCount_le_rank A B
  omega

/-- A matrix of rank at least `r` over a field contains an invertible `r × r` submatrix. -/
private theorem exists_submatrix_mul_eq_one_of_le_rank {A : Matrix m n K} {r : ℕ}
    (hr : r ≤ A.rank) :
    ∃ (f : Fin r → m) (g : Fin r → n) (M' : Matrix (Fin r) (Fin r) K),
      Function.Injective f ∧ Function.Injective g ∧
        A.submatrix f g * M' = 1 ∧ M' * A.submatrix f g = 1 := by
  classical
  have := Fintype.ofFinite m
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.row
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hκ : r ≤ Fintype.card κ := by
    rwa [← finrank_span_eq_card hli, hspan, A.finrank_span_range_row]
  let e₁ : Fin r → κ := (Fintype.equivFin κ).symm ∘ Fin.castLE hκ
  have he₁ : Function.Injective e₁ := (Equiv.injective _).comp (Fin.castLE_injective hκ)
  have hf_rank : (A.submatrix (a ∘ e₁) id).rank = r :=
    ((hli.comp e₁ he₁ : LinearIndependent K (A.submatrix (a ∘ e₁) id).row).rank_matrix).trans
      (Fintype.card_fin r)
  obtain ⟨κ', b, hb, hspan', hli'⟩ := exists_linearIndependent' K (A.submatrix (a ∘ e₁) id).col
  have : Finite κ' := Finite.of_injective b hb
  have := Fintype.ofFinite κ'
  have hκ' : Fintype.card κ' = r := by
    rw [← finrank_span_eq_card hli', hspan', finrank_span_range_col, hf_rank]
  let e₂ : Fin r ≃ κ' := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hκ'])
  obtain ⟨M', hMM'⟩ := exists_mul_eq_one_of_rank_eq_card <|
    (rank_transpose (A.submatrix (a ∘ e₁) (b ∘ e₂))).symm.trans
      (hli'.comp e₂ e₂.injective).rank_matrix
  exact ⟨a ∘ e₁, b ∘ e₂, M', ha.comp he₁, hb.comp e₂.injective, hMM', mul_eq_one_comm.mp hMM'⟩

end FiniteMatrix

variable [Fintype n]

/-- Rigidity is at most the number of entries. -/
theorem rigidity_le_card [Fintype m] (A : Matrix m n K) (r : ℕ) :
    A.rigidity r ≤ Fintype.card m * Fintype.card n :=
  (rigidity_le (B := 0) (by simp)).trans (diffCount_le_card _ _)

/-- **Upper bound on matrix rigidity** ([Valiant1977]; [Lokam2009], §2.1, p. 11, for square
matrices). Every `m × n` matrix over a field has rigidity at most `(|m| - r) (|n| - r)` at target
rank `r`: if `rank A ≤ r` no changes are needed, and if `r < rank A` then `A` contains an
invertible `r × r` submatrix `A_{I, J}`, so `A_{·, J} A_{I, J}⁻¹ A_{I, ·}` has rank at most `r`
and agrees with `A` on all of `I × n` and `m × J`. -/
theorem rigidity_le_mul_sub [Fintype m] (A : Matrix m n K) (r : ℕ) :
    A.rigidity r ≤ (Fintype.card m - r) * (Fintype.card n - r) := by
  rcases le_or_gt A.rank r with hle | hlt
  · simp [rigidity_eq_zero_iff.mpr hle]
  obtain ⟨f, g, M', hf, hg, hMM', hM'M⟩ := exists_submatrix_mul_eq_one_of_le_rank hlt.le
  let B : Matrix m n K := A.submatrix id g * M' * A.submatrix f id
  have hBrank : B.rank ≤ r :=
    (rank_mul_le_right _ _).trans ((rank_le_card_height _).trans_eq (Fintype.card_fin r))
  have hBf : B.submatrix f id = A.submatrix f id := by
    calc B.submatrix f id
        = (A.submatrix id g * M').submatrix f id * A.submatrix f id := rfl
      _ = A.submatrix f g * M' * A.submatrix f id := rfl
      _ = A.submatrix f id := by rw [hMM', Matrix.one_mul]
  have hBg : B.submatrix id g = A.submatrix id g := by
    calc B.submatrix id g
        = A.submatrix id g * M' * (A.submatrix f id).submatrix id g := rfl
      _ = A.submatrix id g * (M' * A.submatrix f g) := Matrix.mul_assoc _ _ _
      _ = A.submatrix id g := by rw [hM'M, Matrix.mul_one]
  have hsub : {p : m × n | A p.1 p.2 ≠ B p.1 p.2} ⊆ (Set.range f)ᶜ ×ˢ (Set.range g)ᶜ :=
    fun ⟨_, _⟩ hij => ⟨fun ⟨a, ha⟩ => hij (ha ▸ congr_fun₂ hBf.symm a _),
      fun ⟨b, hb⟩ => hij (hb ▸ congr_fun₂ hBg.symm _ b)⟩
  refine (rigidity_le hBrank).trans ?_
  calc diffCount A B
      ≤ ((Set.range f)ᶜ ×ˢ (Set.range g)ᶜ).ncard := Set.ncard_le_ncard hsub
    _ = (Set.range f)ᶜ.ncard * (Set.range g)ᶜ.ncard := Set.ncard_prod
    _ = (Fintype.card m - r) * (Fintype.card n - r) := by
        rw [Set.ncard_compl, Set.ncard_compl, Set.ncard_range_of_injective hf,
          Set.ncard_range_of_injective hg]
        simp only [Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Upper bound on the rigidity of a square matrix** ([Valiant1977]; [Lokam2009], §2.1, p. 11).
Every `n × n` matrix over a field has rigidity at most `(|n| - r) ^ 2` at target rank `r`. -/
theorem rigidity_le_sq_sub (A : Matrix n n K) (r : ℕ) :
    A.rigidity r ≤ (Fintype.card n - r) ^ 2 :=
  sq (Fintype.card n - r) ▸ A.rigidity_le_mul_sub r

section One

variable [DecidableEq n]

/-- **The identity matrix of size `n`** has rigidity exactly `n - r`: zeroing all but `r` diagonal
entries attains the lower bound `Matrix.rank_sub_le_rigidity`. -/
theorem rigidity_one (r : ℕ) : (1 : Matrix n n K).rigidity r = Fintype.card n - r := by
  classical
  refine le_antisymm ?_ (by simpa [rank_one] using rank_sub_le_rigidity (1 : Matrix n n K) r)
  rcases le_total (Fintype.card n) r with h | h
  · simp [Nat.sub_eq_zero_of_le h, rigidity_eq_zero_iff.2 (rank_one.trans_le h)]
  -- keep `r` diagonal entries and zero the others
  obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset n)) h
  let w : n → K := fun i => if i ∈ S then 1 else 0
  have hrank : (diagonal w).rank = r := by
    rw [rank_diagonal, Fintype.card_subtype, ← hS.2]
    exact congrArg Finset.card (Finset.ext fun _ => by simp [w])
  refine (rigidity_le (B := diagonal w) hrank.le).trans_eq ?_
  have hset : {p : n × n | (1 : Matrix n n K) p.1 p.2 ≠ diagonal w p.1 p.2} =
      (fun i => (i, i)) '' ((Sᶜ : Finset n) : Set n) := by
    ext ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ∈ S <;> simp [w, hi]
    · simp [one_apply_ne hij, hij, Ne.symm hij]
  rw [diffCount, hset, Set.ncard_image_of_injective _ (fun _ _ h => (Prod.ext_iff.1 h).1),
    Set.ncard_coe_finset, Finset.card_compl, hS.2]

end One

end Matrix

namespace Cslib

section WalshBand

open Finset

/-- Group a weight-dependent sum over all subsets by size. -/
private theorem sum_by_size {α : Type*} (x : Finset α) (f : ℕ → ℕ) :
    ∑ s ∈ x.powerset, f s.card = ∑ j ∈ range (x.card + 1), x.card.choose j * f j := by
  rw [sum_powerset]
  simp [sum_powersetCard]

/-- Split a Boolean column into its supports inside and outside a fixed row. -/
private theorem sum_split {n : ℕ} (x : Finset (Fin n)) (f : ℕ → ℕ → ℕ) :
    ∑ y : Finset (Fin n), f (x ∩ y).card y.card =
      ∑ s ∈ x.powerset, ∑ q ∈ xᶜ.powerset, f s.card (s.card + q.card) := by
  classical
  rw [← sum_product']
  refine sum_nbij' (fun y => (x ∩ y, xᶜ ∩ y)) (fun p => p.1 ∪ p.2) ?_ (by simp) ?_ ?_ ?_
  · simp
  · intro y _
    ext i; by_cases h : i ∈ x <;> simp [h]
  · rintro ⟨s, q⟩ h
    obtain ⟨hs, hq⟩ : s ⊆ x ∧ q ⊆ xᶜ := by simpa using h
    exact Prod.ext (ext fun i => by simp only [mem_inter, mem_union]; grind [mem_compl])
      (ext fun i => by simp only [mem_inter, mem_union]; grind [mem_compl])
  · intro y _
    have hd : Disjoint (x ∩ y) (xᶜ ∩ y) :=
      disjoint_compl_right.mono inter_subset_left inter_subset_left
    have hu : (x ∩ y) ∪ (xᶜ ∩ y) = y := by ext i; by_cases h : i ∈ x <;> simp [h]
    rw [← card_union_of_disjoint hd, hu]

/-- Count central-weight columns whose overlap with a given row misses the interpolation band. -/
theorem card_off_band_row (n lo hi k t : ℕ) (x : Finset (Fin n)) :
    (univ.filter fun y : Finset (Fin n) => lo ≤ y.card ∧ y.card ≤ hi ∧
      ((x ∩ y).card < k ∨ k + t ≤ (x ∩ y).card)).card =
    let a := x.card
    ∑ j ∈ Finset.range (a + 1), ∑ b ∈ Finset.range (n - a + 1),
      if lo ≤ j + b ∧ j + b ≤ hi ∧ (j < k ∨ k + t ≤ j)
      then a.choose j * (n - a).choose b else 0 := by
  classical
  let f (j w : ℕ) := if lo ≤ w ∧ w ≤ hi ∧ (j < k ∨ k + t ≤ j) then 1 else 0
  calc
    _ = ∑ y : Finset (Fin n), f (x ∩ y).card y.card := by simp [f]
    _ = _ := sum_split x f
    _ = _ := by
      rw [sum_by_size x (fun j => ∑ q ∈ xᶜ.powerset, f j (j + q.card))]
      apply sum_congr rfl
      intro j _
      rw [sum_by_size xᶜ (fun b => f j (j + b)), card_compl, Fintype.card_fin, mul_sum]
      apply sum_congr rfl
      intro b _
      simp [f, mul_ite]

/-- Count ordered off-band pairs whose row and column both have central weight. -/
theorem card_off_band_pair (n lo hi k t : ℕ) :
    (univ.filter fun p : Finset (Fin n) × Finset (Fin n) =>
      lo ≤ p.1.card ∧ p.1.card ≤ hi ∧ lo ≤ p.2.card ∧ p.2.card ≤ hi ∧
      ((p.1 ∩ p.2).card < k ∨ k + t ≤ (p.1 ∩ p.2).card)).card =
    ∑ a ∈ range (n + 1), if lo ≤ a ∧ a ≤ hi then
      n.choose a * (∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
        if lo ≤ j + b ∧ j + b ≤ hi ∧ (j < k ∨ k + t ≤ j)
        then a.choose j * (n - a).choose b else 0)
    else 0 := by
  classical
  let row (a : ℕ) := ∑ j ∈ Finset.range (a + 1), ∑ b ∈ Finset.range (n - a + 1),
      if lo ≤ j + b ∧ j + b ≤ hi ∧ (j < k ∨ k + t ≤ j)
      then a.choose j * (n - a).choose b else 0
  let weight (a : ℕ) := if lo ≤ a ∧ a ≤ hi then row a else 0
  calc
    _ = ∑ x : Finset (Fin n), ∑ y : Finset (Fin n),
        (if lo ≤ x.card ∧ x.card ≤ hi ∧ lo ≤ y.card ∧ y.card ≤ hi ∧
          ((x ∩ y).card < k ∨ k + t ≤ (x ∩ y).card) then 1 else 0) := by
      rw [← sum_product']
      simp
    _ = ∑ x : Finset (Fin n), weight x.card := by
      apply sum_congr rfl
      intro x _
      by_cases h : lo ≤ x.card ∧ x.card ≤ hi
      · simpa [weight, h, h.1, h.2, row, ← sum_filter] using card_off_band_row n lo hi k t x
      · simp only [weight, ← and_assoc, h, false_and, ↓reduceIte, sum_const_zero]
    _ = _ := by
      have h := sum_by_size (univ : Finset (Fin n)) weight
      simpa [weight, row, mul_ite] using h

/-- The j-subsets contributing a given coefficient are precisely the j-subsets of z. -/
private theorem sum_subset_coeff {K : Type*} [Field K] {n : ℕ}
    (z : Finset (Fin n)) (j : ℕ) (c : K) :
    (∑ s : {s : Finset (Fin n) // s.card = j}, if s.val ⊆ z then c else 0) =
      c * (z.card.choose j : K) := by
  rw [← sum_subtype (univ.powersetCard j) (fun _ => mem_powersetCard_univ)
    (fun s => if s ⊆ z then c else 0), ← Finset.sum_filter]
  have h : ((univ : Finset (Fin n)).powersetCard j).filter (· ⊆ z) = z.powersetCard j := by
    ext s; simp [and_comm]
  simp [h, nsmul_eq_mul, mul_comm]

/-- Finite interpolation step toward [Alman and Williams, Lemma 3.1][AlmanWilliams2017].
Over every field, the Walsh–Hadamard signs on `t` consecutive overlap sizes agree with
a matrix of rank at most the number of squarefree monomials of degree below `t`. -/
theorem exists_low_rank_eq_walsh_on_band (K : Type*) [Field K] (n k t : ℕ) :
    ∃ A : Matrix (Finset (Fin n)) (Finset (Fin n)) K,
      A.rank ≤ ∑ j : Fin t, n.choose j ∧ ∀ x y, k ≤ (x ∩ y).card →
        (x ∩ y).card < k + t → A x y = (-1 : K) ^ (x ∩ y).card := by
  classical
  obtain ⟨a, ha⟩ := exists_choose_interpolant k t (fun w => (-1 : ℤ) ^ w)
  let I := (j : Fin t) × {s : Finset (Fin n) // s.card = j.val}
  let L : Matrix (Finset (Fin n)) I K := fun x ⟨j, s⟩ => if s.val ⊆ x then (a j : K) else 0
  let R : Matrix I (Finset (Fin n)) K := fun ⟨_, s⟩ y => if s.val ⊆ y then 1 else 0
  refine ⟨L * R, ?_, ?_⟩
  · apply (Matrix.rank_mul_le_left L R).trans
    apply L.rank_le_card_width.trans
    simp [I, Fintype.card_sigma]
  · intro x y lo hi
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    have product (j : Fin t) (s : {s : Finset (Fin n) // s.card = j.val}) :
        L x ⟨j, s⟩ * R ⟨j, s⟩ y = if s.val ⊆ x ∩ y then (a j : K) else 0 := by
      by_cases hx : s.val ⊆ x <;> by_cases hy : s.val ⊆ y <;>
        simp [L, R, hx, hy, subset_inter_iff]
    simp_rw [product, sum_subset_coeff]
    exact_mod_cast congrArg (Int.cast : ℤ → K) (ha (x ∩ y).card lo hi)

end WalshBand

end Cslib
