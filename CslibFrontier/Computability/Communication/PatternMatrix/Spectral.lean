/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Positivity

/-!
# Pattern Matrices and Exact Spectral Norm

Defines Sherstov's pattern-matrix projection `patternProj`, pattern matrix `patternMatrix`,
pattern Boolean function `patternFun`, and Fourier-weighted spectral quantity
`patternSpectralMax`, and proves the exact Euclidean operator norm characterization
`l2_opNorm_patternMatrix_eq` [Sherstov, Theorem 4.3][Sherstov2011PatternMatrix].

## Main definitions

* `Cslib.Communication.patternProj`: the pattern-matrix projection gadget `x i (V i) ^^ w i`.
* `Cslib.Communication.patternMatrix`: the `(n, k)`-pattern matrix of a real function `φ`.
* `Cslib.Communication.patternFun`: the `(n, k)`-pattern Boolean communication problem of `f`.
* `Cslib.Communication.patternSpectralMax`: `max_{S ⊆ Fin n} (|φ̂(S)| / √(k ^ #S))`.

## Main results

* `Cslib.Communication.signMatrix_patternFun`, `Cslib.Communication.sum_patternProj`: sign-matrix
  and fiber-sum identities for pattern matrices.
* `Cslib.Communication.abs_sum_mul_patternMatrix_le`: exact bilinear spectral bound.
* `Cslib.Communication.l2_opNorm_patternMatrix_eq`: exact Euclidean operator norm of
  `patternMatrix n k φ`.
* `Cslib.Communication.patternSpectralMax_le_of_pure_high_degree`: spectral bound for
  pure-high-degree functions.

## References

* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix].
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString
open scoped BigOperators Matrix.Norms.L2Operator

/-! ### Pattern matrices and fiber counting -/

/-- The `(n, k)`-pattern-matrix projection gadget: from Alice's `n × k` bit array `x` and Bob's
block selector `V : Fin n → Fin k` and mask `w : Fin n → Bool`, extract the `n`-bit string
`i ↦ x i (V i) ^^ w i` [Sherstov, Section 3][Sherstov2011PatternMatrix]. -/
@[expose]
def patternProj {n k : ℕ} (x : Fin n → Fin k → Bool) (y : (Fin n → Fin k) × (Fin n → Bool)) :
    Fin n → Bool :=
  fun i => xor (x i (y.1 i)) (y.2 i)

/-- The `(n, k)`-*pattern matrix* of a real function `φ : (Fin n → Bool) → ℝ`: entry `(x, y)` is
`φ (patternProj x y)` [Sherstov, Section 3][Sherstov2011PatternMatrix]. -/
@[expose]
def patternMatrix (n k : ℕ) (φ : (Fin n → Bool) → ℝ) :
    Matrix (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)) ℝ :=
  Matrix.of fun x y => φ (patternProj x y)

/-- The `(n, k)`-*pattern function* of a Boolean function `f : (Fin n → Bool) → Bool`: Alice gets
`x : Fin n → Fin k → Bool`, Bob gets `(V, w) : (Fin n → Fin k) × (Fin n → Bool)`, and the output
is `f (patternProj x (V, w))`. -/
@[expose]
def patternFun (n k : ℕ) (f : (Fin n → Bool) → Bool) :
    (Fin n → Fin k → Bool) → ((Fin n → Fin k) × (Fin n → Bool)) → Bool :=
  fun x y => f (patternProj x y)

/-- The sign matrix of `patternFun n k f` is the pattern matrix of `fun z => signVal (f z)`. -/
theorem signMatrix_patternFun (n k : ℕ) (f : (Fin n → Bool) → Bool) :
    signMatrix ℝ (patternFun n k f) = patternMatrix n k (fun z => signVal (f z)) := by
  ext x y
  rw [signMatrix_apply_eq_signVal]
  rfl

/-- Summing any function of `patternProj x y` over all `(x, y)` equals
`2 ^ (n * k) * k ^ n` times its sum over `z : Fin n → Bool`. -/
theorem sum_patternProj {n k : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Fin k → Bool, ∑ y : (Fin n → Fin k) × (Fin n → Bool),
        g (patternProj x y) =
      (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n * ∑ z : Fin n → Bool, g z := by
  have hinner (x : Fin n → Fin k → Bool) (V : Fin n → Fin k) :
      ∑ w : Fin n → Bool, g (patternProj x (V, w)) = ∑ z : Fin n → Bool, g z := by
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      Equiv.addLeft (fun i => x i (V i))
    refine Fintype.sum_equiv e _ _ fun w => ?_
    rfl
  simp_rw [Fintype.sum_prod_type, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← pow_mul, mul_comm k n, mul_assoc]

/-- Real cardinalities of the Alice and Bob input spaces of an `(n, k)`-pattern matrix. -/
theorem card_patternSides_real (n k : ℕ) :
    (Fintype.card (Fin n → Fin k → Bool) : ℝ) = (2 : ℝ) ^ (n * k) ∧
      (Fintype.card ((Fin n → Fin k) × (Fin n → Bool)) : ℝ) = (2 * (k : ℝ)) ^ n := by
  refine ⟨?_, ?_⟩
  · simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm k n]
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_comm, ← mul_pow]

/-! ### Exact spectral norm of a pattern matrix -/

/-- The coordinate subset of `Fin n × Fin k` selected by `(S, V)`: `{(i, V i) | i ∈ S}`. -/
private def graphOf {n k : ℕ} (S : Finset (Fin n)) (V : Fin n → Fin k) :
    Finset (Fin n × Fin k) :=
  S.image fun i => (i, V i)

private theorem chi_patternProj {n k : ℕ} (S : Finset (Fin n))
    (x : Fin n → Fin k → Bool) (V : Fin n → Fin k) (w : Fin n → Bool) :
    chi ℝ S (patternProj x (V, w)) =
      chi ℝ (graphOf S V) (Function.uncurry x) * chi ℝ S w := by
  have hadd : patternProj x (V, w) = (fun i => x i (V i)) + w := by
    funext i
    simp [patternProj, Bool.add_eq_xor]
  rw [hadd, chi_add]
  congr 1
  have hinj : Set.InjOn (fun i : Fin n => (i, V i)) ↑S := fun i₁ _ i₂ _ h =>
    congrArg Prod.fst h
  rw [graphOf, chi, chi, Finset.prod_image hinj]
  rfl

/-- `graphOf S V = graphOf S' V'` iff `S = S'` and `V` agrees with `V'` on `S`. -/
private theorem graphOf_eq_iff {n k : ℕ} {S S' : Finset (Fin n)} {V V' : Fin n → Fin k} :
    graphOf S V = graphOf S' V' ↔ S = S' ∧ ∀ i ∈ S, V i = V' i := by
  constructor
  · intro h
    have hS : S = S' := by
      ext i
      constructor
      · intro hi
        have hmem : (i, V i) ∈ graphOf S' V' := h ▸ mem_image.mpr ⟨i, hi, rfl⟩
        obtain ⟨i', hi', hpair⟩ := mem_image.mp hmem
        have : i' = i := congrArg Prod.fst hpair
        exact this ▸ hi'
      · intro hi
        have hmem : (i, V' i) ∈ graphOf S V := h.symm ▸ mem_image.mpr ⟨i, hi, rfl⟩
        obtain ⟨i', hi', hpair⟩ := mem_image.mp hmem
        have : i' = i := congrArg Prod.fst hpair
        exact this ▸ hi'
    subst hS
    refine ⟨rfl, fun i hi => ?_⟩
    have hmem : (i, V i) ∈ graphOf S V' := h ▸ mem_image.mpr ⟨i, hi, rfl⟩
    obtain ⟨i', _, hpair⟩ := mem_image.mp hmem
    have hi' : i' = i := congrArg Prod.fst hpair
    subst hi'
    exact (congrArg Prod.snd hpair).symm
  · rintro ⟨rfl, hV⟩
    ext ⟨i, j⟩
    simp only [graphOf, mem_image]
    constructor
    · rintro ⟨i', hi', hpair⟩
      have hi : i' = i := congrArg Prod.fst hpair
      have hj : V i' = j := congrArg Prod.snd hpair
      subst hi hj
      exact ⟨i', hi', Prod.ext rfl (hV i' hi').symm⟩
    · rintro ⟨i', hi', hpair⟩
      have hi : i' = i := congrArg Prod.fst hpair
      have hj : V' i' = j := congrArg Prod.snd hpair
      subst hi hj
      exact ⟨i', hi', Prod.ext rfl (hV i' hi')⟩

/-- Exact count of `V : Fin n → Fin k` agreeing with a fixed `V₀` on `S`: `k ^ (n - #S)`. -/
private theorem card_agree_on {n k : ℕ} (S : Finset (Fin n)) (V₀ : Fin n → Fin k) :
    #(Finset.univ.filter fun V : Fin n → Fin k => ∀ i ∈ S, V i = V₀ i) = k ^ (n - #S) := by
  classical
  let e : {V : Fin n → Fin k // ∀ i ∈ S, V i = V₀ i} ≃ (↥Sᶜ → Fin k) :=
    { toFun := fun V i => V.val i.val
      invFun := fun f =>
        ⟨fun i => if hi : i ∈ S then V₀ i else f ⟨i, mem_compl.mpr hi⟩,
         fun i hi => by simp [hi]⟩
      left_inv := fun ⟨V, hV⟩ => Subtype.ext <| funext fun i => by
        by_cases hi : i ∈ S
        · simp [hi, hV i hi]
        · simp [hi]
      right_inv := fun f => funext fun ⟨i, hi⟩ => by
        have : i ∉ S := mem_compl.mp hi
        simp [this] }
  have hcard : #(Finset.univ.filter fun V : Fin n → Fin k => ∀ i ∈ S, V i = V₀ i) =
      Fintype.card {V : Fin n → Fin k // ∀ i ∈ S, V i = V₀ i} := by
    rw [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    card_compl, Fintype.card_fin]

/-- Exact column-energy identity for a pattern matrix:
`∑ y, (∑ x, patternMatrix n k φ x y * p x) ^ 2` equals
`2 ^ n * ∑ S, φ̂(S) ^ 2 * ∑ V, (∑ x, p x * chi ℝ (graphOf S V) (Function.uncurry x)) ^ 2`. -/
private theorem sum_sq_patternMatrix_mul_eq {n k : ℕ} (φ : (Fin n → Bool) → ℝ)
    (p : (Fin n → Fin k → Bool) → ℝ) :
    ∑ y : (Fin n → Fin k) × (Fin n → Bool),
        (∑ x : Fin n → Fin k → Bool, patternMatrix n k φ x y * p x) ^ 2 =
      (2 : ℝ) ^ n * ∑ S : Finset (Fin n), fourierCoeff φ S ^ 2 *
        ∑ V : Fin n → Fin k,
          (∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf S V) (Function.uncurry x)) ^ 2 := by
  classical
  have hrow (V : Fin n → Fin k) (w : Fin n → Bool) :
      ∑ x : Fin n → Fin k → Bool, patternMatrix n k φ x (V, w) * p x =
        ∑ S : Finset (Fin n),
          (fourierCoeff φ S *
            ∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf S V) (Function.uncurry x)) *
          chi ℝ S w := by
    have hexp (x : Fin n → Fin k → Bool) :
        patternMatrix n k φ x (V, w) * p x =
          ∑ S : Finset (Fin n),
            (fourierCoeff φ S * (p x * chi ℝ (graphOf S V) (Function.uncurry x))) *
              chi ℝ S w := by
      simp only [patternMatrix, Matrix.of_apply]
      conv_lhs => rw [← sum_fourierCoeff_mul_chi φ (patternProj x (V, w))]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [chi_patternProj]
      ring
    sum_ring [hexp]
  have hinner (V : Fin n → Fin k) :
      ∑ w : Fin n → Bool,
          (∑ x : Fin n → Fin k → Bool, patternMatrix n k φ x (V, w) * p x) ^ 2 =
        (2 : ℝ) ^ n * ∑ S : Finset (Fin n),
          (fourierCoeff φ S *
            ∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf S V) (Function.uncurry x)) ^ 2 := by
    simp_rw [hrow V]
    let c : Finset (Fin n) → ℝ := fun S =>
      fourierCoeff φ S *
        ∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf S V) (Function.uncurry x)
    have hparseval :=
      expect_sq_eq_sum_fourierCoeff_sq (fun w : Fin n → Bool => ∑ S, c S * chi ℝ S w)
    have hfc (S : Finset (Fin n)) :
        fourierCoeff (fun w : Fin n → Bool => ∑ T, c T * chi ℝ T w) S = c S :=
      fourierCoeff_sum_mul_chi c S
    simp_rw [hfc] at hparseval
    rw [Fintype.expect_eq_sum_div_card] at hparseval
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by simp
    rw [hcard, div_eq_iff (by positivity)] at hparseval
    linarith
  rw [Fintype.sum_prod_type]
  sum_ring [hinner]

-- Shared fiber-counting sum over `(S, V)` landing on the character `graphOf S₀ V₀`.
private theorem sum_ite_graphOf_eq {n k : ℕ} (S₀ : Finset (Fin n)) (V₀ : Fin n → Fin k)
    (f : Finset (Fin n) → ℝ) :
    ∑ S : Finset (Fin n), ∑ V : Fin n → Fin k,
        (if graphOf S V = graphOf S₀ V₀ then f S else 0) =
      (k : ℝ) ^ (n - #S₀) * f S₀ := by
  classical
  rw [Finset.sum_eq_single S₀]
  · have hcond (V : Fin n → Fin k) : graphOf S₀ V = graphOf S₀ V₀ ↔ ∀ i ∈ S₀, V i = V₀ i := by
      rw [graphOf_eq_iff]
      simp
    simp_rw [hcond]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_agree_on, Nat.cast_pow]
  · intro S _ hS
    refine Finset.sum_eq_zero fun V _ => ?_
    have hne : graphOf S V ≠ graphOf S₀ V₀ := fun h => hS (graphOf_eq_iff.mp h).1
    simp [hne]
  · exact fun h => (h (mem_univ S₀)).elim

private theorem sum_fourier_graphOf_sq_le {n k : ℕ} (hk : 1 ≤ k) (φ : (Fin n → Bool) → ℝ)
    (p' : (Fin n × Fin k → Bool) → ℝ) {B : ℝ}
    (hB : ∀ S : Finset (Fin n), fourierCoeff φ S ^ 2 / (k : ℝ) ^ #S ≤ B) :
    ∑ S : Finset (Fin n), fourierCoeff φ S ^ 2 *
        ∑ V : Fin n → Fin k, ((2 : ℝ) ^ (n * k) * fourierCoeff p' (graphOf S V)) ^ 2 ≤
      (k : ℝ) ^ n * B * ((2 : ℝ) ^ (n * k)) ^ 2 *
        ∑ T : Finset (Fin n × Fin k), fourierCoeff p' T ^ 2 := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hfiber :
      ∑ S : Finset (Fin n), fourierCoeff φ S ^ 2 *
          ∑ V : Fin n → Fin k, ((2 : ℝ) ^ (n * k) * fourierCoeff p' (graphOf S V)) ^ 2 =
        ∑ T : Finset (Fin n × Fin k),
          (∑ q ∈ Finset.univ.filter (fun q : Finset (Fin n) × (Fin n → Fin k) =>
            graphOf q.1 q.2 = T), fourierCoeff φ q.1 ^ 2) *
          ((2 : ℝ) ^ (n * k) * fourierCoeff p' T) ^ 2 := by
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type', ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ) (g := fun q : Finset (Fin n) × (Fin n → Fin k) => graphOf q.1 q.2)
      (f := fun q => fourierCoeff φ q.1 ^ 2 *
        ((2 : ℝ) ^ (n * k) * fourierCoeff p' (graphOf q.1 q.2)) ^ 2) (fun _ _ => mem_univ _),
      Finset.sum_congr rfl fun T _ => ?_]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.mp hq).2]
  rw [hfiber]
  have hT_le (T : Finset (Fin n × Fin k)) :
      ∑ q ∈ Finset.univ.filter (fun q : Finset (Fin n) × (Fin n → Fin k) =>
        graphOf q.1 q.2 = T), fourierCoeff φ q.1 ^ 2 ≤ (k : ℝ) ^ n * B := by
    by_cases hT : ∃ S₀ : Finset (Fin n), ∃ V₀ : Fin n → Fin k, graphOf S₀ V₀ = T
    · obtain ⟨S₀, V₀, hSV₀⟩ := hT
      rw [Finset.sum_filter, Fintype.sum_prod_type, ← hSV₀]
      dsimp only
      rw [sum_ite_graphOf_eq]
      refine (mul_le_mul_of_nonneg_left ((div_le_iff₀ (pow_pos hk_pos #S₀)).mp (hB S₀))
        (by positivity)).trans_eq ?_
      rw [mul_left_comm, ← pow_add,
        Nat.sub_add_cancel (by simpa [Fintype.card_fin] using card_le_univ S₀), mul_comm]
    · rw [Finset.filter_eq_empty_iff.mpr fun q _ hq => hT ⟨q.1, q.2, hq⟩, Finset.sum_empty]
      exact mul_nonneg (by positivity) (le_trans (by positivity) (hB ∅))
  exact (Finset.sum_le_sum fun T _ =>
    mul_le_mul_of_nonneg_right (hT_le T) (sq_nonneg _)).trans_eq (by sum_ring)

private theorem sum_sq_patternMatrix_mul_le {n k : ℕ} (hk : 1 ≤ k) (φ : (Fin n → Bool) → ℝ)
    (p : (Fin n → Fin k → Bool) → ℝ) {B : ℝ}
    (hB : ∀ S : Finset (Fin n), fourierCoeff φ S ^ 2 / (k : ℝ) ^ #S ≤ B) :
    ∑ y : (Fin n → Fin k) × (Fin n → Bool),
        (∑ x : Fin n → Fin k → Bool, patternMatrix n k φ x y * p x) ^ 2 ≤
      (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n * B *
        ∑ x : Fin n → Fin k → Bool, p x ^ 2 := by
  classical
  rw [sum_sq_patternMatrix_mul_eq]
  let p' : (Fin n × Fin k → Bool) → ℝ := fun z => p (Function.curry z)
  have hcard : (Fintype.card (Fin n × Fin k → Bool) : ℝ) = (2 : ℝ) ^ (n * k) := by
    simp [Fintype.card_prod]
  have hpx (S : Finset (Fin n)) (V : Fin n → Fin k) :
      ∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf S V) (Function.uncurry x) =
        (2 : ℝ) ^ (n * k) * fourierCoeff p' (graphOf S V) := by
    have h1 :
        ∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf S V) (Function.uncurry x) =
          ∑ z : Fin n × Fin k → Bool, p' z * chi ℝ (graphOf S V) z :=
      Fintype.sum_equiv (Equiv.curry (Fin n) (Fin k) Bool).symm _ _ fun x => by simp [p']
    rw [h1, fourierCoeff, Fintype.expect_eq_sum_div_card, hcard, mul_div_cancel₀ _ (by positivity)]
  have hp_sq : ∑ x : Fin n → Fin k → Bool, p x ^ 2 =
      (2 : ℝ) ^ (n * k) * ∑ T : Finset (Fin n × Fin k), fourierCoeff p' T ^ 2 := by
    have h1 : ∑ x : Fin n → Fin k → Bool, p x ^ 2 = ∑ z : Fin n × Fin k → Bool, p' z ^ 2 :=
      Fintype.sum_equiv (Equiv.curry (Fin n) (Fin k) Bool).symm _ _ fun x => by simp [p']
    rw [h1, ← expect_sq_eq_sum_fourierCoeff_sq p', Fintype.expect_eq_sum_div_card, hcard,
      mul_div_cancel₀ _ (by positivity)]
  have hgroup := sum_fourier_graphOf_sq_le hk φ p' hB
  simp_rw [← hpx] at hgroup
  refine (mul_le_mul_of_nonneg_left hgroup (by positivity)).trans_eq ?_
  rw [hp_sq, mul_pow]
  ring

/-- The Fourier-weighted spectral quantity
`max_{S ⊆ Fin n} (|φ̂(S)| / √(k ^ #S))` governing the spectral norm of `patternMatrix n k φ`. -/
@[expose]
noncomputable def patternSpectralMax (n k : ℕ) (φ : (Fin n → Bool) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun S : Finset (Fin n) =>
    |fourierCoeff φ S| / √((k : ℝ) ^ #S)

theorem patternSpectralMax_nonneg (n k : ℕ) (φ : (Fin n → Bool) → ℝ) :
    0 ≤ patternSpectralMax n k φ := by
  refine le_trans (by positivity) (Finset.le_sup' (f := fun S : Finset (Fin n) =>
    |fourierCoeff φ S| / √((k : ℝ) ^ #S)) (mem_univ (∅ : Finset (Fin n))))

/-- **Bilinear spectral bound for pattern matrices** [Sherstov, Theorem 4.3]
[Sherstov2011PatternMatrix]: for every `p, q` and `1 ≤ k`,
`|∑ x, ∑ y, p x * patternMatrix n k φ x y * q y| ≤
  √(2 ^ (n * k) * (2 * k) ^ n) * patternSpectralMax n k φ * ‖p‖₂ * ‖q‖₂`. -/
theorem abs_sum_mul_patternMatrix_le {n k : ℕ} (hk : 1 ≤ k) (φ : (Fin n → Bool) → ℝ)
    (p : (Fin n → Fin k → Bool) → ℝ) (q : (Fin n → Fin k) × (Fin n → Bool) → ℝ) :
    |∑ x, ∑ y, p x * patternMatrix n k φ x y * q y| ≤
      (√((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * patternSpectralMax n k φ) *
        √(∑ x, p x ^ 2) * √(∑ y, q y ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hB : ∀ S : Finset (Fin n),
      fourierCoeff φ S ^ 2 / (k : ℝ) ^ #S ≤ patternSpectralMax n k φ ^ 2 := by
    intro S
    have hle : |fourierCoeff φ S| / √((k : ℝ) ^ #S) ≤ patternSpectralMax n k φ :=
      Finset.le_sup' (f := fun S : Finset (Fin n) => |fourierCoeff φ S| / √((k : ℝ) ^ #S))
        (mem_univ S)
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    rwa [div_pow, sq_abs, Real.sq_sqrt (by positivity)] at hsq
  have hsqrt := Real.sqrt_le_sqrt (sum_sq_patternMatrix_mul_le hk φ p hB)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (patternSpectralMax_nonneg n k φ)] at hsqrt
  have hcs := Matrix.abs_sum_mul_le_sqrt_mul_sqrt (patternMatrix n k φ)ᵀ q p
  have hrew : ∑ x, ∑ y, p x * patternMatrix n k φ x y * q y =
      ∑ y, ∑ x, q y * (patternMatrix n k φ)ᵀ y x * p x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [Matrix.transpose_apply]
    ring
  rw [hrew]
  refine hcs.trans ?_
  calc √(∑ y, q y ^ 2) * √(∑ y, ((patternMatrix n k φ)ᵀ *ᵥ p) y ^ 2)
      = √(∑ y, (∑ x, patternMatrix n k φ x y * p x) ^ 2) * √(∑ y, q y ^ 2) := by
          rw [mul_comm]
          rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)

private theorem l2_opNorm_patternMatrix_le {n k : ℕ} (hk : 1 ≤ k) (φ : (Fin n → Bool) → ℝ) :
    ‖patternMatrix n k φ‖ ≤
      √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * patternSpectralMax n k φ := by
  classical
  set lam := √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * patternSpectralMax n k φ
  have hlam_nn : 0 ≤ lam := mul_nonneg (Real.sqrt_nonneg _) (patternSpectralMax_nonneg n k φ)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_of_re_inner_le hlam_nn fun v u hv hu => ?_
  rw [RCLike.re_to_real]
  have hinner :
      inner ℝ ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap
        (patternMatrix n k φ) v) u =
        ∑ x, ∑ y, u.ofLp x * patternMatrix n k φ x y * v.ofLp y := by
    change inner ℝ (WithLp.toLp 2 (patternMatrix n k φ *ᵥ v.ofLp)) (WithLp.toLp 2 u.ofLp) = _
    simp only [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct, mulVec, mul_sum, mul_assoc]
  rw [hinner]
  have hu' : √(∑ x, u.ofLp x ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one u).1 hu.le)
  have hv' : √(∑ y, v.ofLp y ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).1 hv.le)
  calc ∑ x, ∑ y, u.ofLp x * patternMatrix n k φ x y * v.ofLp y
      ≤ |∑ x, ∑ y, u.ofLp x * patternMatrix n k φ x y * v.ofLp y| := le_abs_self _
    _ ≤ lam * √(∑ x, u.ofLp x ^ 2) * √(∑ y, v.ofLp y ^ 2) :=
        abs_sum_mul_patternMatrix_le hk φ u.ofLp v.ofLp
    _ ≤ lam * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hu' hlam_nn) hv' (Real.sqrt_nonneg _)
        (mul_nonneg hlam_nn zero_le_one)
    _ = lam := by ring

private theorem patternMatrix_chi_norm_sq {n k : ℕ} (hk : 1 ≤ k) (φ : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) (V₀ : Fin n → Fin k) :
    let p : (Fin n → Fin k → Bool) → ℝ := fun x => chi ℝ (graphOf S V₀) (Function.uncurry x)
    ∑ y : (Fin n → Fin k) × (Fin n → Bool), (∑ x, patternMatrix n k φ x y * p x) ^ 2 =
      (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n * (fourierCoeff φ S ^ 2 / (k : ℝ) ^ #S) *
        (2 : ℝ) ^ (n * k) := by
  classical
  intro p
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [sum_sq_patternMatrix_mul_eq]
  have horth (T : Finset (Fin n)) (V : Fin n → Fin k) :
      ∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf T V) (Function.uncurry x) =
        if graphOf T V = graphOf S V₀ then (2 : ℝ) ^ (n * k) else 0 := by
    have h1 :
        ∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf T V) (Function.uncurry x) =
          ∑ z : Fin n × Fin k → Bool, chi ℝ (graphOf S V₀) z * chi ℝ (graphOf T V) z :=
      Fintype.sum_equiv (Equiv.curry (Fin n) (Fin k) Bool).symm _ _ fun x => by simp [p]
    rw [h1]
    have h2 := expect_chi_mul_chi (graphOf S V₀) (graphOf T V)
    rw [Fintype.expect_eq_sum_div_card] at h2
    have hcard : (Fintype.card (Fin n × Fin k → Bool) : ℝ) = (2 : ℝ) ^ (n * k) := by
      simp [Fintype.card_prod]
    rw [hcard, div_eq_iff (by positivity)] at h2
    rw [h2]
    by_cases heq : graphOf T V = graphOf S V₀
    · simp [heq]
    · simp [heq, Ne.symm heq]
  simp_rw [horth, apply_ite (fun r : ℝ => r ^ 2), zero_pow (by norm_num : 2 ≠ 0),
    Finset.mul_sum, mul_ite, mul_zero]
  rw [sum_ite_graphOf_eq]
  have hpow : (k : ℝ) ^ (n - #S) = (k : ℝ) ^ n / (k : ℝ) ^ #S := by
    rw [eq_div_iff (pow_ne_zero #S hk_pos.ne'), ← pow_add,
      Nat.sub_add_cancel (by simpa [Fintype.card_fin] using card_le_univ S)]
  rw [hpow, mul_pow]
  ring

private theorem patternMatrix_chi_norm_lower {n k : ℕ} (hk : 1 ≤ k) (φ : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n)) :
    √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * (|fourierCoeff φ S| / √((k : ℝ) ^ #S)) ≤
      ‖patternMatrix n k φ‖ := by
  classical
  set M := patternMatrix n k φ
  let V₀ : Fin n → Fin k := fun _ => ⟨0, by omega⟩
  let p : (Fin n → Fin k → Bool) → ℝ := fun x => chi ℝ (graphOf S V₀) (Function.uncurry x)
  let q : (Fin n → Fin k) × (Fin n → Bool) → ℝ := fun y => ∑ x, M x y * p x
  have hp_sq : ∑ x, p x ^ 2 = (2 : ℝ) ^ (n * k) := by
    have h1 (x : Fin n → Fin k → Bool) : p x ^ 2 = 1 := by simp only [p, sq, chi_mul_self]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm k n]
  have hq_sq := patternMatrix_chi_norm_sq hk φ S V₀
  change ∑ y, q y ^ 2 = _ at hq_sq
  have hbil := Matrix.abs_sum_mul_le_l2_opNorm M p q
  have hsum_eq : ∑ x, ∑ y, p x * M x y * q y = ∑ y, q y ^ 2 := by sum_ring [q]
  rw [hsum_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), hp_sq] at hbil
  by_cases hφ : fourierCoeff φ S = 0
  · simp [hφ]
  · have hq_pos : 0 < √(∑ y, q y ^ 2) := by
      rw [hq_sq]
      have : 0 < fourierCoeff φ S ^ 2 := sq_pos_of_ne_zero hφ
      exact Real.sqrt_pos.mpr (by positivity)
    have hsqrt_q : √(∑ y, q y ^ 2) =
        √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) *
          (|fourierCoeff φ S| / √((k : ℝ) ^ #S)) * √((2 : ℝ) ^ (n * k)) := by
      rw [hq_sq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
    have hcancel : √(∑ y, q y ^ 2) ≤ ‖M‖ * √((2 : ℝ) ^ (n * k)) := by
      refine le_of_mul_le_mul_right ?_ hq_pos
      calc √(∑ y, q y ^ 2) * √(∑ y, q y ^ 2)
          = ∑ y, q y ^ 2 := Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ ‖M‖ * √((2 : ℝ) ^ (n * k)) * √(∑ y, q y ^ 2) := hbil
    rw [hsqrt_q] at hcancel
    exact le_of_mul_le_mul_right hcancel (Real.sqrt_pos.mpr (by positivity))

/-- **Exact Euclidean operator norm of a pattern matrix** [Sherstov, Theorem 4.3]
[Sherstov2011PatternMatrix]: for every `φ : (Fin n → Bool) → ℝ` and `1 ≤ k`,
`‖patternMatrix n k φ‖ = √(2 ^ (n * k) * (2 * k) ^ n) * max_S (|φ̂(S)| / √(k ^ #S))`. -/
theorem l2_opNorm_patternMatrix_eq {n k : ℕ} (hk : 1 ≤ k) (φ : (Fin n → Bool) → ℝ) :
    ‖patternMatrix n k φ‖ =
      √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * patternSpectralMax n k φ := by
  refine le_antisymm (l2_opNorm_patternMatrix_le hk φ) ?_
  have hsup : patternSpectralMax n k φ ≤
      ‖patternMatrix n k φ‖ / √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) :=
    Finset.sup'_le _ _ fun S _ =>
      (le_div_iff₀' (Real.sqrt_pos.mpr (by positivity))).mpr (patternMatrix_chi_norm_lower hk φ S)
  exact (le_div_iff₀' (Real.sqrt_pos.mpr (by positivity))).mp hsup

/-- Spectral-norm corollary for functions orthogonal to all degree-`< d` characters:
`patternSpectralMax n k φ ≤ (𝔼 z, |φ z|) / √(k ^ d)`. -/
theorem patternSpectralMax_le_of_pure_high_degree {n k d : ℕ} (hk : 1 ≤ k)
    (φ : (Fin n → Bool) → ℝ) (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff φ S = 0) :
    patternSpectralMax n k φ ≤ (𝔼 z, |φ z|) / √((k : ℝ) ^ d) := by
  have hk_ge : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine Finset.sup'_le _ _ fun S _ => ?_
  by_cases hS : #S < d
  · rw [horth S hS, abs_zero, zero_div]
    exact div_nonneg (Finset.expect_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)
  · push Not at hS
    have hfc : |fourierCoeff φ S| ≤ 𝔼 z, |φ z| := abs_fourierCoeff_le_expect_abs φ S
    have hpow : (k : ℝ) ^ d ≤ (k : ℝ) ^ #S := pow_le_pow_right₀ hk_ge hS
    have hsqrt : √((k : ℝ) ^ d) ≤ √((k : ℝ) ^ #S) := Real.sqrt_le_sqrt hpow
    have hd_pos : 0 < √((k : ℝ) ^ d) := Real.sqrt_pos.mpr (by positivity)
    exact div_le_div₀ (Finset.expect_nonneg fun _ _ => abs_nonneg _) hfc hd_pos hsqrt


end Cslib.Communication
