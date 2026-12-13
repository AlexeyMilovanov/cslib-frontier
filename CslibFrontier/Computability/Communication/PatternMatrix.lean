/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.PaturiSimon
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.MinskyPapert
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Computability.Communication.Forster
import CslibFrontier.Foundations.BooleanAnalysis.ThresholdDegree
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sherstov's pattern matrix method

This module formalizes Alexander Sherstov's *pattern matrix method*
[Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]: the exact spectral-norm
characterization of pattern matrices via Boolean Fourier analysis, the generalized discrepancy
method for two-party randomized communication complexity, approximate-degree LP duality, the
pattern-matrix lifting theorem `R_ε(M(f)) = Ω(deg_ε(f))`, and smooth-dual sign-rank and
unbounded-error lifting via Forster's theorem and the Paturi–Simon theorem.

## Pattern matrices and exact spectral norm

For `n, k : ℕ` with `1 ≤ k`, Alice holds a matrix of bits `x : Fin n → Fin k → Bool` (`n` blocks
of `k` bits), Bob holds a block-selection vector `V : Fin n → Fin k` together with a mask
`w : Fin n → Bool`, and the projection gadget extracts one masked bit from each block:

`patternProj x (V, w) i = x i (V i) ^^ w i`.

The `(n, k)`-*pattern matrix* of a real function `φ : (Fin n → Bool) → ℝ` is the
`2 ^ (n * k) × (2 * k) ^ n` real matrix `patternMatrix n k φ x y = φ (patternProj x y)`
[Sherstov, Section 3][Sherstov2011PatternMatrix], and the corresponding Boolean communication
problem is `patternFun n k f x y = f (patternProj x y)`.

By orthogonality of Boolean characters over the mask `w` and grouping the induced characters on
`Fin n × Fin k → Bool`, the Euclidean operator norm of `patternMatrix n k φ` is computed *exactly*
(`l2_opNorm_patternMatrix_eq`, [Sherstov, Theorem 4.3][Sherstov2011PatternMatrix]):

`‖patternMatrix n k φ‖ = √(2 ^ (n * k) * (2 * k) ^ n) * max_{S ⊆ Fin n} (|φ̂(S)| / √(k ^ |S|))`.

## Generalized discrepancy and approximate-degree lifting

For any finite Boolean function `f : X → Y → Bool` and any nonzero real matrix `Ψ : Matrix X Y ℝ`
having high inner product `∑_{x,y} Ψ x y * signVal (f x y) ≥ γ * ‖Ψ‖₁` and small rectangle sums
`|∑_{x ∈ A, y ∈ B} Ψ x y| ≤ D * ‖Ψ‖₁`, every public-coin (or private-coin) randomized protocol of
depth `c` solving `f` with error at most `ε` satisfies `γ - 2 * ε ≤ 2 ^ c * D`
(`PublicCoin.generalized_discrepancy_bound`, `PrivateCoin.generalized_discrepancy_bound`,
[Sherstov, Theorem 2.4][Sherstov2011PatternMatrix]).

By Hahn–Banach separation on the closed convex Minkowski sum of `BitString.lowDegree ℝ (Fin n) d`
and the compact `ℓ^∞` ball of radius `ε`, any Boolean function `f` that cannot be `ε`-approximated
in `ℓ^∞` by a degree-`d` polynomial (`¬ IsApproxByDegree d ε f`) admits a *dual polynomial* `ψ`
orthogonal to all degree-`≤ d` characters, with `∑ z, |ψ z| = 1` and correlation
`ε < ∑ z, ψ z * signVal (f z)` (`exists_isDualPoly_of_not_isApproxByDegree`,
[Sherstov, Fact 2.1][Sherstov2011PatternMatrix]). Lifting `ψ` to `patternMatrix n k ψ` gives the
**pattern matrix lifting theorem** (`PublicCoin.patternFun_ecomplexity_lower_bound`,
`PublicCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree`,
[Sherstov, Theorem 1.1 and Section 5][Sherstov2011PatternMatrix]):

`(ε₀ - 2 * ε) * √(k ^ (d + 1)) ≤ 2 ^ c`.

For smooth dual polynomials, combining the exact spectral norm of `patternMatrix n k ψ` with
Forster's theorem (`Forster.lean`) and the Paturi–Simon theorem (`PaturiSimon.lean`) lifts to
sign-rank and unbounded-error (`UPP`) complexity — both in the robust margin-deficit form
(`signRank_patternFun_robust`, following [RazborovSherstov2010]) and in the uniform-margin
specialization `δ / 2 ^ n ≤ signVal (f z) * ψ z` (`signRank_patternFun_ge_of_smooth_dual`,
`uppComplexityFun_patternFun_ge_of_smooth_dual`).

## Explicit separations

1. **Minsky–Papert `tribes (4 * m ^ 2) m` (`AC⁰`):** chaining
   `BitString.not_isPTF_minskyPapert_of_lt` (`MinskyPapert.lean`) through
   `not_isApproxByDegree_of_not_isPTF` yields an explicit depth-3 `AC⁰` pattern function with
   `Ω(m) = Ω(N ^ (1 / 3))` public-coin and private-coin bounded-error randomized communication
   complexity (`patternFun_tribes_publicCoin_lower_bound`,
   `patternFun_tribes_privateCoin_lower_bound`).
2. **Parity (`Cslib.parity n`):** `patternFun n 4 (parity n)` has exact linear randomized
   communication complexity, sign-rank at least `2 ^ n`, and unbounded-error communication
   complexity at least `n` (`patternFun_parity_publicCoin_lower_bound`,
   `signRank_patternFun_parity_ge`, `uppComplexityFun_patternFun_parity_ge`).

## Main definitions

* `Cslib.Communication.patternProj`: the pattern-matrix projection gadget `x i (V i) ^^ w i`.
* `Cslib.Communication.patternMatrix`: the `(n, k)`-pattern matrix of a real function `φ`.
* `Cslib.Communication.patternFun`: the `(n, k)`-pattern Boolean communication problem of `f`.
* `Cslib.Communication.patternSpectralMax`: `max_{S ⊆ Fin n} (|φ̂(S)| / √(k ^ #S))`.
* `Cslib.Communication.absPMF`: `ℓ¹`-normalized distribution `|Ψ x y| / ‖Ψ‖₁` of a nonzero matrix.
* `Cslib.Communication.IsApproxByDegree`: `ε`-approximation in `ℓ^∞` by degree-`d` polynomials.
* `Cslib.Communication.IsDualPoly`: a degree-`d` dual polynomial with advantage `γ`.

## Main results

* `Cslib.Communication.signMatrix_patternFun`, `Cslib.Communication.sum_patternProj`: sign-matrix
  and fiber-sum identities for pattern matrices.

* `Cslib.Communication.abs_sum_mul_patternMatrix_le`,
  `Cslib.Communication.abs_sum_rect_patternMatrix_le_of_pure_high_degree`,
  `Cslib.Communication.exists_discrepancy_patternFun_le_of_signed_dual`,
  `Cslib.Communication.exists_discrepancy_patternFun_le_of_not_isPTF`: exact bilinear spectral
  bound, rectangle bound for pure-high-degree duals, and PTF discrepancy lifting.
* `Cslib.Communication.l2_opNorm_patternMatrix_eq`: exact Euclidean operator norm of
  `patternMatrix n k φ` [Sherstov, Theorem 4.3][Sherstov2011PatternMatrix].
* `Cslib.Communication.Protocol.generalized_discrepancy_bound`,
  `Cslib.Communication.PublicCoin.generalized_discrepancy_bound`,
  `Cslib.Communication.PrivateCoin.generalized_discrepancy_bound`: the generalized discrepancy
  method [Sherstov, Theorem 2.4][Sherstov2011PatternMatrix].
* `Cslib.Communication.exists_isDualPoly_of_not_isApproxByDegree`: LP duality between approximate
  degree and dual polynomials [Sherstov, Fact 2.1][Sherstov2011PatternMatrix].
* `Cslib.Communication.PublicCoin.patternFun_ecomplexity_lower_bound`,
  `Cslib.Communication.PublicCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree`,
  `Cslib.Communication.PrivateCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree`:
  Sherstov's pattern-matrix randomized communication lower bounds.
* `Cslib.Communication.signRank_patternFun_robust`,
  `Cslib.Communication.signRank_patternFun_ge_of_smooth_dual`,
  `Cslib.Communication.uppComplexityFun_patternFun_ge_of_smooth_dual`: robust and smooth-dual
  lifting to sign-rank and unbounded-error communication complexity.
* `Cslib.Communication.patternFun_tribes_publicCoin_lower_bound`,
  `Cslib.Communication.patternFun_tribes_privateCoin_lower_bound`,
  `Cslib.Communication.patternFun_parity_publicCoin_lower_bound`,
  `Cslib.Communication.signRank_patternFun_parity_ge`,
  `Cslib.Communication.uppComplexityFun_patternFun_parity_ge`: explicit lower bounds for
  Minsky–Papert tribes and parity.

## References

* [A. A. Sherstov, *The Pattern Matrix Method*][Sherstov2011PatternMatrix]
* [M. Minsky and S. Papert, *Perceptrons*][MinskyPapert1969]
* [J. Forster, *A linear lower bound on the unbounded error probabilistic communication
  complexity*][Forster2002]
* [A. A. Razborov and A. A. Sherstov, *The sign-rank of AC⁰*][RazborovSherstov2010]
* [R. Paturi and J. Simon, *Probabilistic communication complexity*][PaturiSimon1986]
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString Probability
open scoped BigOperators Matrix.Norms.L2Operator Pointwise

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

/-- Grouping the Fourier energy over `(S, V)` by distinct characters `T : Finset (Fin n × Fin k)`
on `Fin n × Fin k → Bool`. -/
private theorem sum_sq_patternMatrix_mul_le {n k : ℕ} (hk : 1 ≤ k) (φ : (Fin n → Bool) → ℝ)
    (p : (Fin n → Fin k → Bool) → ℝ) {B : ℝ}
    (hB : ∀ S : Finset (Fin n), fourierCoeff φ S ^ 2 / (k : ℝ) ^ #S ≤ B) :
    ∑ y : (Fin n → Fin k) × (Fin n → Bool),
        (∑ x : Fin n → Fin k → Bool, patternMatrix n k φ x y * p x) ^ 2 ≤
      (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n * B *
        ∑ x : Fin n → Fin k → Bool, p x ^ 2 := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [sum_sq_patternMatrix_mul_eq]
  -- Rewrite `p` on `Fin n × Fin k → Bool` via `Equiv.curry`.
  let p' : (Fin n × Fin k → Bool) → ℝ := fun z => p (Function.curry z)
  have hpx (S : Finset (Fin n)) (V : Fin n → Fin k) :
      ∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf S V) (Function.uncurry x) =
        (2 : ℝ) ^ (n * k) * fourierCoeff p' (graphOf S V) := by
    have h1 :
        ∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf S V) (Function.uncurry x) =
          ∑ z : Fin n × Fin k → Bool, p' z * chi ℝ (graphOf S V) z :=
      Fintype.sum_equiv (Equiv.curry (Fin n) (Fin k) Bool).symm _ _ fun x => by
        simp [p']
    rw [h1, fourierCoeff, Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (Fin n × Fin k → Bool) : ℝ) = (2 : ℝ) ^ (n * k) := by
      simp [Fintype.card_prod]
    rw [hcard, mul_div_cancel₀ _ (by positivity)]
  have hp_sq : ∑ x : Fin n → Fin k → Bool, p x ^ 2 =
      (2 : ℝ) ^ (n * k) * ∑ T : Finset (Fin n × Fin k), fourierCoeff p' T ^ 2 := by
    have h1 : ∑ x : Fin n → Fin k → Bool, p x ^ 2 = ∑ z : Fin n × Fin k → Bool, p' z ^ 2 :=
      Fintype.sum_equiv (Equiv.curry (Fin n) (Fin k) Bool).symm _ _ fun x => by simp [p']
    rw [h1, ← expect_sq_eq_sum_fourierCoeff_sq p', Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card (Fin n × Fin k → Bool) : ℝ) = (2 : ℝ) ^ (n * k) := by
      simp [Fintype.card_prod]
    rw [hcard, mul_div_cancel₀ _ (by positivity)]
  -- Each distinct `T = graphOf S V` arises for a unique `S` and exactly `k ^ (n - #S)` maps `V`.
  have hgroup :
      ∑ S : Finset (Fin n), fourierCoeff φ S ^ 2 *
          ∑ V : Fin n → Fin k,
            (∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf S V) (Function.uncurry x)) ^ 2 ≤
        (k : ℝ) ^ n * B * ((2 : ℝ) ^ (n * k)) ^ 2 *
          ∑ T : Finset (Fin n × Fin k), fourierCoeff p' T ^ 2 := by
    -- Express the LHS as a double sum over `T : Finset (Fin n × Fin k)` and `(S, V)` with
    -- `graphOf S V = T`.
    have hfiber :
        ∑ S : Finset (Fin n), fourierCoeff φ S ^ 2 *
            ∑ V : Fin n → Fin k,
              (∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf S V) (Function.uncurry x)) ^ 2 =
          ∑ T : Finset (Fin n × Fin k),
            (∑ S : Finset (Fin n), ∑ V : Fin n → Fin k,
              if graphOf S V = T then fourierCoeff φ S ^ 2 else 0) *
            ((2 : ℝ) ^ (n * k) * fourierCoeff p' T) ^ 2 := by
      simp_rw [hpx, Finset.mul_sum]
      have hre :
          ∀ S : Finset (Fin n), ∀ V : Fin n → Fin k,
            fourierCoeff φ S ^ 2 * ((2 : ℝ) ^ (n * k) * fourierCoeff p' (graphOf S V)) ^ 2 =
              ∑ T : Finset (Fin n × Fin k),
                (if graphOf S V = T then fourierCoeff φ S ^ 2 else 0) *
                  ((2 : ℝ) ^ (n * k) * fourierCoeff p' T) ^ 2 := by
        intro S V
        rw [Finset.sum_eq_single (graphOf S V)]
        · simp
        · intro T _ hT; simp [Ne.symm hT]
        · intro h; exact (h (mem_univ _)).elim
      sum_ring [hre]
    rw [hfiber]
    have hcoeff_le (T : Finset (Fin n × Fin k)) :
        ∑ S : Finset (Fin n), ∑ V : Fin n → Fin k,
            (if graphOf S V = T then fourierCoeff φ S ^ 2 else 0) ≤
          (k : ℝ) ^ n * B := by
      by_cases hT : ∃ S₀ : Finset (Fin n), ∃ V₀ : Fin n → Fin k, graphOf S₀ V₀ = T
      · obtain ⟨S₀, V₀, hSV₀⟩ := hT
        rw [Finset.sum_eq_single S₀]
        · have hVsum :
              ∑ V : Fin n → Fin k, (if graphOf S₀ V = T then fourierCoeff φ S₀ ^ 2 else 0) =
                (k : ℝ) ^ (n - #S₀) * fourierCoeff φ S₀ ^ 2 := by
            have hcond (V : Fin n → Fin k) :
                graphOf S₀ V = T ↔ ∀ i ∈ S₀, V i = V₀ i := by
              rw [← hSV₀, graphOf_eq_iff]
              simp
            simp_rw [hcond]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              card_agree_on, Nat.cast_pow]
          rw [hVsum]
          have hpow : (k : ℝ) ^ (n - #S₀) * (k : ℝ) ^ #S₀ = (k : ℝ) ^ n := by
            rw [← pow_add, Nat.sub_add_cancel (by simpa [Fintype.card_fin] using card_le_univ S₀)]
          have hB₀ := hB S₀
          have hmul : fourierCoeff φ S₀ ^ 2 ≤ B * (k : ℝ) ^ #S₀ :=
            (div_le_iff₀ (pow_pos hk_pos #S₀)).mp hB₀
          calc (k : ℝ) ^ (n - #S₀) * fourierCoeff φ S₀ ^ 2
              ≤ (k : ℝ) ^ (n - #S₀) * (B * (k : ℝ) ^ #S₀) :=
                mul_le_mul_of_nonneg_left hmul (by positivity)
            _ = ((k : ℝ) ^ (n - #S₀) * (k : ℝ) ^ #S₀) * B := by ring
            _ = (k : ℝ) ^ n * B := by rw [hpow]
        · intro S _ hS
          refine Finset.sum_eq_zero fun V _ => ?_
          have hne : graphOf S V ≠ T := fun h => hS ((graphOf_eq_iff.mp (h.trans hSV₀.symm)).1)
          simp [hne]
        · intro h; exact (h (mem_univ S₀)).elim
      · have h0 :
            ∑ S : Finset (Fin n), ∑ V : Fin n → Fin k,
              (if graphOf S V = T then fourierCoeff φ S ^ 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun S _ => Finset.sum_eq_zero fun V _ => ?_
          have hne : graphOf S V ≠ T := fun h => hT ⟨S, V, h⟩
          simp [hne]
        rw [h0]
        have hB_nn : 0 ≤ B := le_trans (by positivity) (hB ∅)
        positivity
    calc ∑ T : Finset (Fin n × Fin k),
            (∑ S : Finset (Fin n), ∑ V : Fin n → Fin k,
              if graphOf S V = T then fourierCoeff φ S ^ 2 else 0) *
            ((2 : ℝ) ^ (n * k) * fourierCoeff p' T) ^ 2
        ≤ ∑ T : Finset (Fin n × Fin k),
            ((k : ℝ) ^ n * B) * ((2 : ℝ) ^ (n * k) * fourierCoeff p' T) ^ 2 :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (hcoeff_le T) (sq_nonneg _)
      _ = (k : ℝ) ^ n * B * ((2 : ℝ) ^ (n * k)) ^ 2 *
            ∑ T : Finset (Fin n × Fin k), fourierCoeff p' T ^ 2 := by
          sum_ring
  calc (2 : ℝ) ^ n * ∑ S : Finset (Fin n), fourierCoeff φ S ^ 2 *
          ∑ V : Fin n → Fin k,
            (∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf S V) (Function.uncurry x)) ^ 2
      ≤ (2 : ℝ) ^ n * ((k : ℝ) ^ n * B * ((2 : ℝ) ^ (n * k)) ^ 2 *
          ∑ T : Finset (Fin n × Fin k), fourierCoeff p' T ^ 2) :=
        mul_le_mul_of_nonneg_left hgroup (by positivity)
    _ = (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n * B *
          ((2 : ℝ) ^ (n * k) * ∑ T : Finset (Fin n × Fin k), fourierCoeff p' T ^ 2) := by
        rw [mul_pow]
        ring
    _ = (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n * B * ∑ x : Fin n → Fin k → Bool, p x ^ 2 := by
        rw [hp_sq]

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
  have hcol := sum_sq_patternMatrix_mul_le hk φ p hB
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt
    (Finset.univ : Finset ((Fin n → Fin k) × (Fin n → Bool)))
    (fun y => |∑ x, patternMatrix n k φ x y * p x|) (fun y => |q y|)
  have hrew : ∑ x, ∑ y, p x * patternMatrix n k φ x y * q y =
      ∑ y, (∑ x, patternMatrix n k φ x y * p x) * q y := by
    sum_ring
  have hstep1 : |∑ x, ∑ y, p x * patternMatrix n k φ x y * q y| ≤
      √(∑ y, (∑ x, patternMatrix n k φ x y * p x) ^ 2) * √(∑ y, q y ^ 2) := by
    rw [hrew]
    calc |∑ y, (∑ x, patternMatrix n k φ x y * p x) * q y|
        ≤ ∑ y, |(∑ x, patternMatrix n k φ x y * p x) * q y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y, |∑ x, patternMatrix n k φ x y * p x| * |q y| :=
          Finset.sum_congr rfl fun y _ => abs_mul _ _
      _ ≤ √(∑ y, |∑ x, patternMatrix n k φ x y * p x| ^ 2) * √(∑ y, |q y| ^ 2) := hcs
      _ = √(∑ y, (∑ x, patternMatrix n k φ x y * p x) ^ 2) * √(∑ y, q y ^ 2) := by
          simp only [sq_abs]
  have hstep2 : √(∑ y, (∑ x, patternMatrix n k φ x y * p x) ^ 2) ≤
      (√((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * patternSpectralMax n k φ) *
        √(∑ x, p x ^ 2) := by
    have hsqrt := Real.sqrt_le_sqrt hcol
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (patternSpectralMax_nonneg n k φ)] at hsqrt
    exact hsqrt
  exact hstep1.trans (mul_le_mul_of_nonneg_right hstep2 (Real.sqrt_nonneg _))

/-- **Exact Euclidean operator norm of a pattern matrix** [Sherstov, Theorem 4.3]
[Sherstov2011PatternMatrix]: for every `φ : (Fin n → Bool) → ℝ` and `1 ≤ k`,
`‖patternMatrix n k φ‖ = √(2 ^ (n * k) * (2 * k) ^ n) * max_S (|φ̂(S)| / √(k ^ #S))`. -/
theorem l2_opNorm_patternMatrix_eq {n k : ℕ} (hk : 1 ≤ k) (φ : (Fin n → Bool) → ℝ) :
    ‖patternMatrix n k φ‖ =
      √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * patternSpectralMax n k φ := by
  classical
  set M := patternMatrix n k φ
  set lam := √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * patternSpectralMax n k φ
  have hlam_nn : 0 ≤ lam := mul_nonneg (Real.sqrt_nonneg _) (patternSpectralMax_nonneg n k φ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  refine le_antisymm ?_ ?_
  · -- Upper bound `‖M‖ ≤ lam`.
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hlam_nn fun v => ?_
    have hv_norm : ‖v‖ = √(∑ y, v.ofLp y ^ 2) := by
      simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    have hMv_norm :
        ‖((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap M) v‖ =
          √(∑ x, (M *ᵥ v.ofLp) x ^ 2) := by
      have hMv_eq :
          ((Matrix.toEuclideanLin (𝕜 := ℝ)).trans LinearMap.toContinuousLinearMap M) v =
            WithLp.toLp 2 (M *ᵥ v.ofLp) := rfl
      rw [hMv_eq]
      simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    rw [hv_norm, hMv_norm]
    set s := √(∑ x, (M *ᵥ v.ofLp) x ^ 2)
    have hbil := abs_sum_mul_patternMatrix_le hk φ (M *ᵥ v.ofLp) v.ofLp
    change |∑ x, ∑ y, (M *ᵥ v.ofLp) x * M x y * v.ofLp y| ≤
      lam * s * √(∑ y, v.ofLp y ^ 2) at hbil
    have heq : ∑ x, ∑ y, (M *ᵥ v.ofLp) x * M x y * v.ofLp y = ∑ x, (M *ᵥ v.ofLp) x ^ 2 := by
      sum_ring [mulVec, dotProduct]
    rw [heq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hbil
    rcases (Real.sqrt_nonneg (∑ x, (M *ᵥ v.ofLp) x ^ 2)).eq_or_lt with h0 | hpos
    · change 0 = s at h0
      rw [← h0]
      positivity
    · refine le_of_mul_le_mul_left ?_ hpos
      calc s * s = ∑ x, (M *ᵥ v.ofLp) x ^ 2 :=
            Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ lam * s * √(∑ y, v.ofLp y ^ 2) := hbil
        _ = s * (lam * √(∑ y, v.ofLp y ^ 2)) := by ring
  · -- Lower bound `lam ≤ ‖M‖`: test against the eigenvector `p = chi ℝ (graphOf S V₀)`.
    have hle : ∀ S : Finset (Fin n),
        √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * (|fourierCoeff φ S| / √((k : ℝ) ^ #S)) ≤
          ‖M‖ := by
      intro S
      let V₀ : Fin n → Fin k := fun _ => ⟨0, by omega⟩
      let p : (Fin n → Fin k → Bool) → ℝ := fun x => chi ℝ (graphOf S V₀) (Function.uncurry x)
      let q : (Fin n → Fin k) × (Fin n → Bool) → ℝ := fun y => ∑ x, M x y * p x
      have hp_sq : ∑ x, p x ^ 2 = (2 : ℝ) ^ (n * k) := by
        have h1 (x : Fin n → Fin k → Bool) : p x ^ 2 = 1 := by
          simp only [p, sq, chi_mul_self]
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
        rw [← pow_mul, mul_comm k n]
      have hq_sq : ∑ y, q y ^ 2 =
          (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n * (fourierCoeff φ S ^ 2 / (k : ℝ) ^ #S) *
            (2 : ℝ) ^ (n * k) := by
        have hident := sum_sq_patternMatrix_mul_eq φ p
        change ∑ y, q y ^ 2 = _ at hident
        rw [hident]
        -- For every `(T, V)`, `∑ x, p x * chi (graphOf T V) x` is `2 ^ (n * k)` iff
        -- `graphOf T V = graphOf S V₀`, else `0`.
        have horth (T : Finset (Fin n)) (V : Fin n → Fin k) :
            ∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf T V) (Function.uncurry x) =
              if graphOf T V = graphOf S V₀ then (2 : ℝ) ^ (n * k) else 0 := by
          have h1 :
              ∑ x : Fin n → Fin k → Bool, p x * chi ℝ (graphOf T V) (Function.uncurry x) =
                ∑ z : Fin n × Fin k → Bool,
                  chi ℝ (graphOf S V₀) z * chi ℝ (graphOf T V) z :=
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
        simp_rw [horth]
        rw [Finset.sum_eq_single S]
        · have hV :
              ∑ V : Fin n → Fin k,
                (if graphOf S V = graphOf S V₀ then (2 : ℝ) ^ (n * k) else 0) ^ 2 =
                (k : ℝ) ^ (n - #S) * ((2 : ℝ) ^ (n * k)) ^ 2 := by
            have hcond (V : Fin n → Fin k) :
                graphOf S V = graphOf S V₀ ↔ ∀ i ∈ S, V i = V₀ i := by
              rw [graphOf_eq_iff]; simp
            simp_rw [hcond, apply_ite (fun r : ℝ => r ^ 2), zero_pow (by norm_num : 2 ≠ 0)]
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              card_agree_on, Nat.cast_pow]
          rw [hV]
          have hpow : (k : ℝ) ^ (n - #S) = (k : ℝ) ^ n / (k : ℝ) ^ #S := by
            rw [eq_div_iff (pow_ne_zero #S hk_pos.ne'), ← pow_add,
              Nat.sub_add_cancel (by simpa [Fintype.card_fin] using card_le_univ S)]
          rw [hpow, mul_pow]
          ring
        · intro T _ hTS
          have h0 :
              ∑ V : Fin n → Fin k,
                (if graphOf T V = graphOf S V₀ then (2 : ℝ) ^ (n * k) else 0) ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun V _ => ?_
            have hne : graphOf T V ≠ graphOf S V₀ := fun h => hTS (graphOf_eq_iff.mp h).1
            simp [hne]
          rw [h0, mul_zero]
        · intro h; exact (h (mem_univ S)).elim
      have hbil := Matrix.abs_sum_mul_le_l2_opNorm M p q
      have hsum_eq : ∑ x, ∑ y, p x * M x y * q y = ∑ y, q y ^ 2 := by
        sum_ring [q]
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
    -- Take the maximum over `S : Finset (Fin n)`.
    have hsup : patternSpectralMax n k φ ≤ ‖M‖ / √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) := by
      refine Finset.sup'_le _ _ fun S _ => ?_
      exact (le_div_iff₀' (Real.sqrt_pos.mpr (by positivity))).mpr (hle S)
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

/-! ### Generalized discrepancy method -/

/-- Normalize a nonzero real matrix `Ψ` to the probability mass function `|Ψ x y| / ‖Ψ‖₁`. -/
@[expose]
noncomputable def absPMF {X Y : Type*} [Fintype X] [Fintype Y] (Ψ : Matrix X Y ℝ)
    (hnorm : 0 < ∑ x, ∑ y, |Ψ x y|) : PMF (X × Y) :=
  PMF.ofFintype (fun q : X × Y => ENNReal.ofReal (|Ψ q.1 q.2| / ∑ x, ∑ y, |Ψ x y|)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg (abs_nonneg _) hnorm.le),
      Fintype.sum_prod_type]
    dsimp only
    simp_rw [← Finset.sum_div]
    rw [div_self hnorm.ne', ENNReal.ofReal_one]

private theorem absPMF_toReal {X Y : Type*} [Fintype X] [Fintype Y] (Ψ : Matrix X Y ℝ)
    (hnorm : 0 < ∑ x, ∑ y, |Ψ x y|) (x : X) (y : Y) :
    (absPMF Ψ hnorm (x, y)).toReal = |Ψ x y| / ∑ a, ∑ b, |Ψ a b| := by
  simp only [absPMF, PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hnorm.le)

/-- **Generalized discrepancy bound for deterministic protocols**
[Sherstov, Theorem 2.4][Sherstov2011PatternMatrix]: if `Ψ` has positive `ℓ¹` norm, correlation at
least `γ * ‖Ψ‖₁` with `f`, and rectangle sums bounded by `D * ‖Ψ‖₁`, then any deterministic
protocol `P` erring with probability at most `ε` under `|Ψ| / ‖Ψ‖₁` satisfies
`γ - 2 * ε ≤ 2 ^ P.depth * D`. -/
theorem Protocol.generalized_discrepancy_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Protocol X Y Bool) (f : X → Y → Bool) (Ψ : Matrix X Y ℝ)
    (hnorm : 0 < ∑ x, ∑ y, |Ψ x y|) {γ D ε : ℝ}
    (hcorr : γ * (∑ x, ∑ y, |Ψ x y|) ≤ ∑ x, ∑ y, Ψ x y * signVal (f x y))
    (hrect : ∀ (A : Finset X) (B : Finset Y),
      |∑ x ∈ A, ∑ y ∈ B, Ψ x y| ≤ D * (∑ x, ∑ y, |Ψ x y|))
    (herr : P.distributionalError (absPMF Ψ hnorm) (fun x y b => f x y = b) ≤ ε) :
    γ - 2 * ε ≤ (2 : ℝ) ^ P.depth * D := by
  classical
  set Z : ℝ := ∑ x, ∑ y, |Ψ x y|
  let ν := absPMF Ψ hnorm
  let g : X → Y → Bool := fun x y => decide (Ψ x y < 0)
  have hνg (x : X) (y : Y) : (ν (x, y)).toReal * signVal (g x y) = Ψ x y / Z := by
    rw [absPMF_toReal]
    by_cases h : Ψ x y < 0
    · simp only [g, decide_eq_true h, signVal_true, abs_of_neg h, Z]; ring
    · simp only [g, decide_eq_false h, signVal_false, abs_of_nonneg (not_lt.mp h), mul_one, Z]
  have hdisc : discrepancy ν g ≤ D := ciSup_le fun S => by
    simp_rw [hνg, ← Finset.sum_div, abs_div, abs_of_pos hnorm]
    exact (div_le_iff₀ hnorm).mpr (hrect S.1 S.2)
  have hupper : |∑ x, ∑ y, (Ψ x y / Z) * signVal (P.run x y)| ≤ (2 : ℝ) ^ P.depth * D := by
    have h1 := P.abs_sum_mul_signVal_le ν g
    simp_rw [hνg] at h1
    have hleaf : (P.leafCount : ℝ) ≤ (2 : ℝ) ^ P.depth := by
      exact_mod_cast P.leafCount_le_two_pow_depth
    exact h1.trans <| (mul_le_mul_of_nonneg_left hdisc (Nat.cast_nonneg _)).trans <|
      mul_le_mul_of_nonneg_right hleaf (discrepancy_nonneg.trans hdisc)
  have herr_sum : ∑ x, ∑ y, (if f x y ≠ P.run x y then |Ψ x y| / Z else 0) ≤ ε := by
    rw [Protocol.distributionalError, PMF.errorProb_eq_sum, Fintype.sum_prod_type] at herr
    refine le_trans (le_of_eq ?_) herr
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : f x y = P.run x y <;> simp [h, absPMF_toReal, Z]
  have hpt (x : X) (y : Y) :
      Ψ x y / Z * signVal (f x y) - 2 * (if f x y ≠ P.run x y then |Ψ x y| / Z else 0) ≤
        Ψ x y / Z * signVal (P.run x y) := by
    by_cases h : f x y = P.run x y
    · simp [h]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
      have hneg : signVal (P.run x y) = -signVal (f x y) := by
        cases hf : f x y <;> cases hp : P.run x y <;> simp_all
      rw [hneg, mul_neg]
      have h1 : Ψ x y / Z * signVal (f x y) ≤ |Ψ x y| / Z := by
        calc Ψ x y / Z * signVal (f x y) ≤ |Ψ x y / Z * signVal (f x y)| := le_abs_self _
          _ = |Ψ x y| / Z := by rw [abs_mul, abs_signVal, mul_one, abs_div, abs_of_pos hnorm]
      linarith
  have hsum_pt :
      (∑ x, ∑ y, Ψ x y / Z * signVal (f x y)) -
        2 * ∑ x, ∑ y, (if f x y ≠ P.run x y then |Ψ x y| / Z else 0) ≤
        ∑ x, ∑ y, Ψ x y / Z * signVal (P.run x y) := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum] using
      Finset.sum_le_sum (s := Finset.univ) fun x _ =>
        Finset.sum_le_sum (s := Finset.univ) fun y _ => hpt x y
  have hcorr' : γ ≤ ∑ x, ∑ y, Ψ x y / Z * signVal (f x y) := by
    have : ∑ x, ∑ y, Ψ x y / Z * signVal (f x y) = (∑ x, ∑ y, Ψ x y * signVal (f x y)) / Z := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    rw [this, le_div_iff₀ hnorm]
    exact hcorr
  exact (by linarith : γ - 2 * ε ≤ ∑ x, ∑ y, Ψ x y / Z * signVal (P.run x y)).trans
    ((le_abs_self _).trans hupper)

/-- **Generalized discrepancy bound for public-coin randomized protocols**
[Sherstov, Theorem 2.4][Sherstov2011PatternMatrix]: if `μ` solves `f` with worst-case error at
most `ε` and depth at most `c`, then `γ - 2 * ε ≤ 2 ^ c * D`. -/
theorem PublicCoin.generalized_discrepancy_bound {X Y : Type*} [Fintype X] [Fintype Y]
    {μ : PublicCoin X Y Bool} {c : ℕ} {f : X → Y → Bool} (Ψ : Matrix X Y ℝ)
    (hnorm : 0 < ∑ x, ∑ y, |Ψ x y|) {γ D ε : ℝ}
    (hcorr : γ * (∑ x, ∑ y, |Ψ x y|) ≤ ∑ x, ∑ y, Ψ x y * signVal (f x y))
    (hrect : ∀ (A : Finset X) (B : Finset Y),
      |∑ x ∈ A, ∑ y ∈ B, Ψ x y| ≤ D * (∑ x, ∑ y, |Ψ x y|))
    (hsol : μ.Solves ε (fun x y b => f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    γ - 2 * ε ≤ (2 : ℝ) ^ c * D := by
  obtain ⟨P, hPmem, hPerr⟩ := hsol.exists_distributionalError_le (absPMF Ψ hnorm) (by simp)
  have hPdepth : P.depth ≤ c := Nat.cast_le.mp ((PublicCoin.depth_le_depth hPmem).trans hdepth)
  have hD_nn : 0 ≤ D := by
    have := le_trans (abs_nonneg _) (hrect ∅ ∅)
    nlinarith
  calc γ - 2 * ε ≤ (2 : ℝ) ^ P.depth * D :=
        P.generalized_discrepancy_bound f Ψ hnorm hcorr hrect hPerr
    _ ≤ (2 : ℝ) ^ c * D :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hPdepth) hD_nn

/-- **Generalized discrepancy bound for private-coin randomized protocols**: follows immediately
from the public-coin bound via `PrivateCoin.toPublicCoin`. -/
theorem PrivateCoin.generalized_discrepancy_bound {X Y : Type*} [Fintype X] [Fintype Y]
    {a b c : ℕ} {P : PrivateCoin a b X Y Bool} {f : X → Y → Bool} (Ψ : Matrix X Y ℝ)
    (hnorm : 0 < ∑ x, ∑ y, |Ψ x y|) {γ D ε : ℝ}
    (hcorr : γ * (∑ x, ∑ y, |Ψ x y|) ≤ ∑ x, ∑ y, Ψ x y * signVal (f x y))
    (hrect : ∀ (A : Finset X) (B : Finset Y),
      |∑ x ∈ A, ∑ y ∈ B, Ψ x y| ≤ D * (∑ x, ∑ y, |Ψ x y|))
    (hsol : P.Solves ε (fun x y b => f x y = b) Set.univ Set.univ)
    (hdepth : P.depth ≤ c) :
    γ - 2 * ε ≤ (2 : ℝ) ^ c * D := by
  refine PublicCoin.generalized_discrepancy_bound (μ := P.toPublicCoin) Ψ hnorm hcorr hrect
    hsol.toPublicCoin ?_
  calc P.toPublicCoin.depth ≤ P.depth := PrivateCoin.depth_toPublicCoin_le P
    _ ≤ c := Nat.cast_le.mpr hdepth

/-! ### Approximate degree and LP duality -/

/-- A Boolean function `f : (Fin n → Bool) → Bool` is `ε`-approximated in `ℓ^∞` by degree-`d`
real polynomials when there exists `p ∈ BitString.lowDegree ℝ (Fin n) d` with
`|signVal (f z) - p z| ≤ ε` for every `z` [Sherstov, Section 2.1][Sherstov2011PatternMatrix]. -/
@[expose]
def IsApproxByDegree {n : ℕ} (d : ℕ) (ε : ℝ) (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ p : (Fin n → Bool) → ℝ, p ∈ lowDegree ℝ (Fin n) d ∧ ∀ z, |signVal (f z) - p z| ≤ ε

/-- A *dual polynomial* of pure high degree `> d` and advantage `γ` for `f : (Fin n → Bool) → Bool`
is a real function `ψ` orthogonal to all degree-`≤ d` characters, with `∑ z, |ψ z| = 1` and
`γ ≤ ∑ z, ψ z * signVal (f z)` [Sherstov, Fact 2.1][Sherstov2011PatternMatrix]. -/
structure IsDualPoly {n : ℕ} (d : ℕ) (γ : ℝ) (f : (Fin n → Bool) → Bool)
    (ψ : (Fin n → Bool) → ℝ) : Prop where
  /-- Orthogonality to all characters of degree at most `d`. -/
  orth : ∀ S : Finset (Fin n), #S ≤ d → fourierCoeff ψ S = 0
  /-- `ℓ¹` normalization `∑ z, |ψ z| = 1`. -/
  l1_eq_one : ∑ z, |ψ z| = 1
  /-- Correlation with `signVal ∘ f` is at least `γ`. -/
  corr_ge : γ ≤ ∑ z, ψ z * signVal (f z)

/-- If `f` is `ε`-approximated by a degree-`d` polynomial with `ε < 1`, then `f` is a polynomial
threshold function of degree at most `d` (`BitString.IsPTF d f`). -/
theorem isPTF_of_isApproxByDegree {n d : ℕ} {ε : ℝ} {f : (Fin n → Bool) → Bool}
    (hε : ε < 1) (h : IsApproxByDegree d ε f) : IsPTF d f := by
  obtain ⟨p, hpdeg, hperr⟩ := h
  refine isPTF_iff.mpr ⟨p, mem_lowDegree_iff_fourierCoeff_eq_zero.mp hpdeg, fun z => ?_⟩
  have h1 := hperr z
  have h2 : signVal (f z) * (signVal (f z) - p z) ≤ ε := by
    calc signVal (f z) * (signVal (f z) - p z)
        ≤ |signVal (f z) * (signVal (f z) - p z)| := le_abs_self _
      _ = |signVal (f z) - p z| := by rw [abs_mul, abs_signVal, one_mul]
      _ ≤ ε := h1
  have h3 : signVal (f z) * (signVal (f z) - p z) = 1 - signVal (f z) * p z := by
    rw [mul_sub, signVal_mul_self]
  linarith

/-- Contrapositive: if `¬ IsPTF d f`, then `f` cannot be `ε`-approximated by any degree-`d`
polynomial for any `ε < 1`. -/
theorem not_isApproxByDegree_of_not_isPTF {n d : ℕ} {ε : ℝ} {f : (Fin n → Bool) → Bool}
    (hε : ε < 1) (h : ¬ IsPTF d f) : ¬ IsApproxByDegree d ε f :=
  fun happrox => h (isPTF_of_isApproxByDegree hε happrox)

/-- **Approximate-degree LP duality** [Sherstov, Fact 2.1][Sherstov2011PatternMatrix]: if `f`
cannot be `ε`-approximated by a degree-`d` real polynomial (`0 ≤ ε`), then there exists a dual
polynomial `ψ` orthogonal to all degree-`≤ d` characters with `∑ z, |ψ z| = 1` and correlation
strictly greater than `ε` (hence `IsDualPoly d ε f ψ`). -/
theorem exists_isDualPoly_of_not_isApproxByDegree {n d : ℕ} {ε : ℝ} {f : (Fin n → Bool) → Bool}
    (hε : 0 ≤ ε) (hnot : ¬ IsApproxByDegree d ε f) :
    ∃ ψ : (Fin n → Bool) → ℝ, IsDualPoly d ε f ψ ∧ ε < ∑ z, ψ z * signVal (f z) := by
  classical
  let E := (Fin n → Bool) → ℝ
  let V : Set E := (lowDegree ℝ (Fin n) d : Set E)
  let B : Set E := Set.pi Set.univ fun _ : Fin n → Bool => Set.Icc (-ε) ε
  let K : Set E := V + B
  have hV_conv : Convex ℝ V := (lowDegree ℝ (Fin n) d).convex
  have hV_closed : IsClosed V := Submodule.isClosed_of_finiteDimensional (lowDegree ℝ (Fin n) d)
  have hB_conv : Convex ℝ B := convex_pi fun _ _ => convex_Icc (-ε) ε
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hK_conv : Convex ℝ K := hV_conv.add hB_conv
  have hK_closed : IsClosed K := by
    refine IsSeqClosed.isClosed fun seq x hseq hlim => ?_
    choose p hp e he hpe using hseq
    obtain ⟨e₀, he₀, φ, hφ_mono, hφ_lim⟩ := hB_compact.tendsto_subseq he
    have hp_lim : Filter.Tendsto (fun m => p (φ m)) Filter.atTop (nhds (x - e₀)) := by
      refine ((hlim.comp hφ_mono.tendsto_atTop).sub hφ_lim).congr fun m => ?_
      exact (eq_sub_of_add_eq (hpe (φ m))).symm
    have hp₀ : x - e₀ ∈ V :=
      hV_closed.mem_of_tendsto hp_lim (Filter.Eventually.of_forall fun m => hp (φ m))
    exact ⟨x - e₀, hp₀, e₀, he₀, sub_add_cancel x e₀⟩
  let F : E := fun z => signVal (f z)
  have hF_notMem : F ∉ K := by
    rintro ⟨p, hpV, e, heB, hpe⟩
    apply hnot
    refine ⟨p, hpV, fun z => ?_⟩
    have hz : e z ∈ Set.Icc (-ε) ε := heB z (Set.mem_univ z)
    have hdiff : signVal (f z) - p z = e z := by
      have := congrFun hpe z
      change p z + e z = signVal (f z) at this
      linarith
    rw [hdiff, abs_le]
    exact hz
  obtain ⟨L, u, hL_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hF_notMem
  -- Represent the linear functional `L` by its point weights `w z := L (Pi.single z 1)`.
  let w : (Fin n → Bool) → ℝ := fun z => L (Pi.single z 1)
  have hL_eq (g : E) : L g = ∑ z : Fin n → Bool, w z * g z := by
    have hg : g = ∑ z : Fin n → Bool, g z • Pi.single z (1 : ℝ) := by
      funext x
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hg]
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  -- `0 ∈ K`, so `0 < u < L F`.
  have h0B : (0 : E) ∈ B := fun _ _ => ⟨by change -ε ≤ 0; linarith, by change (0 : ℝ) ≤ ε; exact hε⟩
  have h0K : (0 : E) ∈ K := ⟨0, Submodule.zero_mem _, 0, h0B, add_zero 0⟩
  have hu_pos : 0 < u := by simpa using hL_lt 0 h0K
  -- Since `V ⊆ K` is a linear subspace and `L` is bounded above on `V`, `L` vanishes on `V`.
  have hL_vanish (p : E) (hp : p ∈ lowDegree ℝ (Fin n) d) : L p = 0 := by
    by_contra hne
    let t : ℝ := (|u| + 1) / L p
    have htV : t • p ∈ V := Submodule.smul_mem _ t hp
    have htK : t • p ∈ K := ⟨t • p, htV, 0, h0B, add_zero _⟩
    have hlt := hL_lt (t • p) htK
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
    linarith [le_abs_self u]
  -- Evaluate `L` on the sign vector `e z = ε * sign(w z) ∈ B ⊆ K`.
  let e : E := fun z => if 0 ≤ w z then ε else -ε
  have heB : e ∈ B := fun z _ => by
    dsimp only [e]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  have heK : e ∈ K := ⟨0, Submodule.zero_mem _, e, heB, zero_add e⟩
  have hLe : L e = ε * ∑ z, |w z| := by
    rw [hL_eq e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [e]
    split_ifs with hz
    · rw [abs_of_nonneg hz]; ring
    · rw [abs_of_neg (not_le.mp hz)]; ring
  have hcorr_w : ε * ∑ z, |w z| < ∑ z, w z * signVal (f z) := by
    have h1 := hL_lt e heK
    rw [hLe] at h1
    rw [hL_eq F] at hu_lt
    exact h1.trans hu_lt
  have hnorm_pos : 0 < ∑ z, |w z| := by
    have hsum_pos : 0 < ∑ z, w z * signVal (f z) := by
      have : 0 < L F := hu_pos.trans hu_lt
      rwa [hL_eq F] at this
    by_contra hle
    push Not at hle
    have h0 : ∀ z, w z = 0 := fun z => by
      have hge : 0 ≤ ∑ y, |w y| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have heq0 : ∑ y, |w y| = 0 := le_antisymm hle hge
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp heq0
        z (mem_univ z))
    simp [h0] at hsum_pos
  -- Normalize `ψ := (∑ z, |w z|)⁻¹ • w`.
  set Z := ∑ z, |w z|
  let ψ : (Fin n → Bool) → ℝ := fun z => w z / Z
  have hψ_mul (g : (Fin n → Bool) → ℝ) : ∑ z, ψ z * g z = (∑ z, w z * g z) / Z := by
    simp_rw [ψ, div_mul_eq_mul_div, ← Finset.sum_div]
  have hψ_orth : ∀ S : Finset (Fin n), #S ≤ d → fourierCoeff ψ S = 0 := fun S hS => by
    rw [fourierCoeff, Fintype.expect_eq_sum_div_card, hψ_mul, ← hL_eq,
      hL_vanish _ (lowDegree_mono hS (chi_mem_lowDegree S)), zero_div, zero_div]
  have hψ_l1 : ∑ z, |ψ z| = 1 := by
    simp_rw [ψ, abs_div, abs_of_pos hnorm_pos, ← Finset.sum_div]
    exact div_self hnorm_pos.ne'
  have hψ_corr : ε < ∑ z, ψ z * signVal (f z) := by
    rw [hψ_mul, lt_div_iff₀ hnorm_pos]
    exact hcorr_w
  exact ⟨ψ, ⟨hψ_orth, hψ_l1, hψ_corr.le⟩, hψ_corr⟩

/-! ### Sherstov's pattern-matrix randomized communication lower bounds -/

private theorem patternSpectralMax_le_of_l1_eq_one {n k d : ℕ} (hk : 1 ≤ k)
    {ψ : (Fin n → Bool) → ℝ} (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1) :
    patternSpectralMax n k ψ ≤ (1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ d) := by
  have h1 := patternSpectralMax_le_of_pure_high_degree (d := d) hk ψ horth
  have hexp : 𝔼 z : Fin n → Bool, |ψ z| = 1 / (2 : ℝ) ^ n := by
    rw [Fintype.expect_eq_sum_div_card, hl1]; simp
  rwa [hexp] at h1

/-- **Cardinality-sensitive rectangle sum bound for a pure-high-degree pattern matrix**: if `ψ` is
orthogonal to degree `< d` and `∑ z, |ψ z| = 1`, then every rectangle `A × B` of
`patternMatrix n k ψ` (`1 ≤ k`) satisfies
`|∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y| ≤
  (√(2 ^ (n * k) * (2 * k) ^ n) * ((1 / 2 ^ n) / √(k ^ d))) * √(#A * #B)`. -/
theorem abs_sum_rect_patternMatrix_le {n k d : ℕ} (hk : 1 ≤ k)
    {ψ : (Fin n → Bool) → ℝ} (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1) (A : Finset (Fin n → Fin k → Bool))
    (B : Finset ((Fin n → Fin k) × (Fin n → Bool))) :
    |∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y| ≤
      (√((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ d))) *
        √((#A : ℝ) * (#B : ℝ)) := by
  have hspec_max := patternSpectralMax_le_of_l1_eq_one hk horth hl1
  have hbil := abs_sum_mul_patternMatrix_le hk ψ
    (fun x => if x ∈ A then 1 else 0) (fun y => if y ∈ B then 1 else 0)
  have hsum_AB :
      ∑ x, ∑ y, (if x ∈ A then (1 : ℝ) else 0) * patternMatrix n k ψ x y *
          (if y ∈ B then 1 else 0) =
        ∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y := by
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have hA : √(∑ x : Fin n → Fin k → Bool, (if x ∈ A then (1 : ℝ) else 0) ^ 2) = √(#A : ℝ) := by
    congr 1; simp
  have hB : √(∑ y : (Fin n → Fin k) × (Fin n → Bool),
      (if y ∈ B then (1 : ℝ) else 0) ^ 2) = √(#B : ℝ) := by
    congr 1; simp
  rw [hsum_AB, hA, hB] at hbil
  refine hbil.trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hspec_max (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- **Rectangle sum bound for a pure-high-degree pattern matrix**: if `ψ` is orthogonal to degree
`< d` and `∑ z, |ψ z| = 1`, then every rectangle `A × B` of `patternMatrix n k ψ` (`1 ≤ k`) has
signed sum bounded by `((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) / √(k ^ d)`. -/
theorem abs_sum_rect_patternMatrix_le_of_pure_high_degree {n k d : ℕ} (hk : 1 ≤ k)
    {ψ : (Fin n → Bool) → ℝ} (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1) (A : Finset (Fin n → Fin k → Bool))
    (B : Finset ((Fin n → Fin k) × (Fin n → Bool))) :
    |∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y| ≤
      (1 / √((k : ℝ) ^ d)) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hA_le : (#A : ℝ) ≤ (2 : ℝ) ^ (n * k) := by
    exact_mod_cast (card_le_univ A).trans_eq (by simp [pow_mul'])
  have hB_le : (#B : ℝ) ≤ (2 * (k : ℝ)) ^ n := by
    exact_mod_cast (card_le_univ B).trans_eq (by simp [Fintype.card_prod, mul_pow, mul_comm])
  calc |∑ x ∈ A, ∑ y ∈ B, patternMatrix n k ψ x y|
      ≤ (√((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ d))) *
          √((#A : ℝ) * (#B : ℝ)) := abs_sum_rect_patternMatrix_le hk horth hl1 A B
    _ ≤ (√((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ d))) *
          √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) :=
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (mul_le_mul hA_le hB_le (Nat.cast_nonneg _) (by positivity)))
          (by positivity)
    _ = ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * ((1 / (2 : ℝ) ^ n) / √((k : ℝ) ^ d)) := by
        rw [mul_right_comm, Real.mul_self_sqrt (by positivity)]
    _ = (1 / √((k : ℝ) ^ d)) * ((2 : ℝ) ^ (n * k) * (k : ℝ) ^ n) := by
        rw [mul_pow]
        field_simp

/-- **Pattern-matrix discrepancy lifting from a signed pure-high-degree dual**: if `ψ` is
orthogonal to degree `≤ d`, `ℓ¹`-normalized (`∑ z, |ψ z| = 1`), and agrees in sign with `f`
(`0 ≤ signVal (f z) * ψ z`), then under `ν = absPMF (patternMatrix n k ψ)` (`1 ≤ k`), the
communication problem `patternFun n k f` has discrepancy at most `1 / √(k ^ (d + 1))`. -/
theorem exists_discrepancy_patternFun_le_of_signed_dual {n k d : ℕ} (hk : 1 ≤ k)
    {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ}
    (horth : ∀ S : Finset (Fin n), #S ≤ d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1) (hsign : ∀ z, 0 ≤ signVal (f z) * ψ z) :
    ∃ ν : PMF ((Fin n → Fin k → Bool) × ((Fin n → Fin k) × (Fin n → Bool))),
      discrepancy ν (patternFun n k f) ≤ 1 / √((k : ℝ) ^ (d + 1)) := by
  let Ψ := patternMatrix n k ψ
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hnorm_eq : ∑ x, ∑ y, |Ψ x y| = (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n := by
    simpa only [Ψ, patternMatrix, Matrix.of_apply, hl1, mul_one] using
      sum_patternProj (n := n) (k := k) (fun z => |ψ z|)
  have hnorm_pos : 0 < ∑ x, ∑ y, |Ψ x y| := by rw [hnorm_eq]; positivity
  let ν := absPMF Ψ hnorm_pos
  refine ⟨ν, ?_⟩
  obtain ⟨A, B, hAB⟩ := exists_abs_sum_eq_discrepancy ν (patternFun n k f)
  rw [← hAB]
  have hterm (x : Fin n → Fin k → Bool) (y : (Fin n → Fin k) × (Fin n → Bool)) :
      (ν (x, y)).toReal * signVal (patternFun n k f x y) = Ψ x y / (∑ a, ∑ b, |Ψ a b|) := by
    have hnu : (ν (x, y)).toReal = |Ψ x y| / (∑ a, ∑ b, |Ψ a b|) := by
      simp only [ν, absPMF, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) hnorm_pos.le)
    rw [hnu, div_mul_eq_mul_div]
    congr 1
    have h1 : signVal (f (patternProj x y)) * ψ (patternProj x y) = |ψ (patternProj x y)| := by
      rw [← abs_of_nonneg (hsign (patternProj x y)), abs_mul, abs_signVal, one_mul]
    have h2 : |ψ (patternProj x y)| * signVal (f (patternProj x y)) = ψ (patternProj x y) := by
      rw [← h1, mul_comm (signVal _), mul_assoc, signVal_mul_self, mul_one]
    simpa [Ψ, patternMatrix, patternFun] using h2
  simp_rw [hterm, ← Finset.sum_div, abs_div, abs_of_pos hnorm_pos, div_le_iff₀ hnorm_pos, hnorm_eq]
  exact abs_sum_rect_patternMatrix_le_of_pure_high_degree hk
    (fun S hS => horth S (Nat.lt_succ_iff.mp hS)) hl1 A B

private theorem sqrt_four_pow (d : ℕ) : √(((4 : ℕ) : ℝ) ^ d) = (2 : ℝ) ^ d := by
  rw [Nat.cast_ofNat, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 d, pow_mul,
    Real.sqrt_sq (by positivity)]

/-- `ℓ¹`-normalized Hahn–Banach PTF dual via
`Cslib.BooleanAnalysis.exists_hasSignDual_of_not_isPTF`. -/
private theorem exists_signed_ptf_dual_of_not_isPTF {N d : ℕ} {f : (Fin N → Bool) → Bool}
    (hnot : ¬ IsPTF d f) :
    ∃ ψ : (Fin N → Bool) → ℝ,
      (∀ S : Finset (Fin N), #S ≤ d → fourierCoeff ψ S = 0) ∧
      (∑ z, |ψ z| = 1) ∧
      (∀ z, 0 ≤ signVal (f z) * ψ z) := by
  obtain ⟨w, hw⟩ := Cslib.BooleanAnalysis.exists_hasSignDual_of_not_isPTF hnot
  set Z := ∑ z, |w z|
  have hZ_pos : 0 < Z := by
    dsimp only [Z]
    rw [hw.sum_abs_eq]
    exact hw.sum_pos
  refine ⟨fun z => Z⁻¹ * w z,
    Cslib.BooleanAnalysis.hasPureHighDegree_iff.1 (hw.pureHighDegree.smul Z⁻¹), ?_, fun z => ?_⟩
  · simp_rw [abs_mul, abs_of_pos (inv_pos.mpr hZ_pos), ← Finset.mul_sum]
    exact inv_mul_cancel₀ hZ_pos.ne'
  · rw [← mul_left_comm]
    exact mul_nonneg (inv_nonneg.mpr hZ_pos.le) (hw.nonneg z)

/-- **Exponential pattern-matrix discrepancy bound from threshold degree**
[Sherstov2011PatternMatrix]: if `¬ IsPTF d f`, then there exists a distribution `ν` on the
`(N, k)`-pattern matrix (`1 ≤ k`) under which `patternFun N k f` has discrepancy at most
`1 / √(k ^ (d + 1))`. -/
theorem exists_discrepancy_patternFun_le_of_not_isPTF {N k d : ℕ} (hk : 1 ≤ k)
    {f : (Fin N → Bool) → Bool} (hnot : ¬ IsPTF d f) :
    ∃ ν : PMF ((Fin N → Fin k → Bool) × ((Fin N → Fin k) × (Fin N → Bool))),
      discrepancy ν (patternFun N k f) ≤ 1 / √((k : ℝ) ^ (d + 1)) := by
  obtain ⟨ψ, horth, hl1, hsign⟩ := exists_signed_ptf_dual_of_not_isPTF hnot
  exact exists_discrepancy_patternFun_le_of_signed_dual hk horth hl1 hsign

/-- Specializes `exists_discrepancy_patternFun_le_of_not_isPTF` to `k = 4`, simplifying
`√(4 ^ (d + 1))` to `2 ^ (d + 1)`. -/
theorem exists_discrepancy_patternFun_four_le_of_not_isPTF {n d : ℕ}
    {f : (Fin n → Bool) → Bool} (hnot : ¬ IsPTF d f) :
    ∃ ν : PMF ((Fin n → Fin 4 → Bool) × ((Fin n → Fin 4) × (Fin n → Bool))),
      discrepancy ν (patternFun n 4 f) ≤ 1 / (2 : ℝ) ^ (d + 1) := by
  obtain ⟨ν, hν⟩ := exists_discrepancy_patternFun_le_of_not_isPTF (k := 4) (by omega) hnot
  rw [sqrt_four_pow] at hν
  exact ⟨ν, hν⟩

/-- **Sherstov's pattern-matrix lifting theorem (dual-polynomial form, public-coin)**
[Sherstov, Theorem 1.1 and Section 5][Sherstov2011PatternMatrix]: if `f : (Fin n → Bool) → Bool`
admits a dual polynomial `ψ` orthogonal to degree `≤ d` with advantage `γ`, then every public-coin
protocol of depth at most `c` computing `patternFun n k f` (`1 ≤ k`) with error at most `ε`
satisfies `(γ - 2 * ε) * √(k ^ (d + 1)) ≤ 2 ^ c`. -/
theorem PublicCoin.patternFun_ecomplexity_lower_bound {n k d c : ℕ} (hk : 1 ≤ k)
    {γ ε : ℝ} {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ}
    (hdual : IsDualPoly d γ f ψ)
    {μ : PublicCoin (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)) Bool}
    (hsol : μ.Solves ε (fun x y b => patternFun n k f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    (γ - 2 * ε) * √((k : ℝ) ^ (d + 1)) ≤ (2 : ℝ) ^ c := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let Ψ := patternMatrix n k ψ
  have hnorm_eq : ∑ x, ∑ y, |Ψ x y| = (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n := by
    have h := sum_patternProj (n := n) (k := k) (fun z => |ψ z|)
    simpa only [Ψ, patternMatrix, Matrix.of_apply, hdual.l1_eq_one, mul_one] using h
  have hnorm_pos : 0 < ∑ x, ∑ y, |Ψ x y| := by rw [hnorm_eq]; positivity
  have hcorr : γ * (∑ x, ∑ y, |Ψ x y|) ≤ ∑ x, ∑ y, Ψ x y * signVal (patternFun n k f x y) := by
    have h := sum_patternProj (n := n) (k := k) (fun z => ψ z * signVal (f z))
    rw [hnorm_eq]
    have hrew : ∑ x, ∑ y, Ψ x y * signVal (patternFun n k f x y) =
        (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n * ∑ z, ψ z * signVal (f z) := by
      simpa only [Ψ, patternMatrix, patternFun, Matrix.of_apply] using h
    rw [hrew]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n * k) * (k : ℝ) ^ n := by positivity
    nlinarith [hdual.corr_ge]
  have hrect : ∀ (A : Finset (Fin n → Fin k → Bool))
      (B : Finset ((Fin n → Fin k) × (Fin n → Bool))),
      |∑ x ∈ A, ∑ y ∈ B, Ψ x y| ≤ (1 / √((k : ℝ) ^ (d + 1))) * (∑ x, ∑ y, |Ψ x y|) := fun A B => by
    rw [hnorm_eq]
    exact abs_sum_rect_patternMatrix_le_of_pure_high_degree hk
      (fun S hS => hdual.orth S (Nat.lt_succ_iff.mp hS)) hdual.l1_eq_one A B
  have hgd := PublicCoin.generalized_discrepancy_bound Ψ hnorm_pos hcorr hrect hsol hdepth
  have hsqrt_pos : 0 < √((k : ℝ) ^ (d + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hgd hsqrt_pos.le
  rw [mul_assoc, one_div_mul_cancel hsqrt_pos.ne', mul_one] at hmul
  exact hmul

/-- **Sherstov's pattern-matrix lifting theorem from approximate degree (public-coin)**
[Sherstov, Theorem 1.1][Sherstov2011PatternMatrix]: if `f : (Fin n → Bool) → Bool` cannot be
`ε₀`-approximated by a degree-`d` polynomial (`0 ≤ ε₀`), then every public-coin protocol of depth
at most `c` computing `patternFun n k f` (`1 ≤ k`) with error at most `ε` satisfies
`(ε₀ - 2 * ε) * √(k ^ (d + 1)) ≤ 2 ^ c`. -/
theorem PublicCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree
    {n k d c : ℕ} (hk : 1 ≤ k) {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀)
    {f : (Fin n → Bool) → Bool} (hnot : ¬ IsApproxByDegree d ε₀ f)
    {μ : PublicCoin (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)) Bool}
    (hsol : μ.Solves ε (fun x y b => patternFun n k f x y = b) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    (ε₀ - 2 * ε) * √((k : ℝ) ^ (d + 1)) ≤ (2 : ℝ) ^ c := by
  obtain ⟨ψ, hdual, _⟩ := exists_isDualPoly_of_not_isApproxByDegree hε₀ hnot
  exact PublicCoin.patternFun_ecomplexity_lower_bound hk hdual hsol hdepth

/-- **Sherstov's pattern-matrix lifting theorem from approximate degree (private-coin)**: the same
exponential lower bound holds for private-coin randomized protocols. -/
theorem PrivateCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree
    {n k d a b c : ℕ} (hk : 1 ≤ k) {ε₀ ε : ℝ} (hε₀ : 0 ≤ ε₀)
    {f : (Fin n → Bool) → Bool} (hnot : ¬ IsApproxByDegree d ε₀ f)
    {P : PrivateCoin a b (Fin n → Fin k → Bool) ((Fin n → Fin k) × (Fin n → Bool)) Bool}
    (hsol : P.Solves ε (fun x y b => patternFun n k f x y = b) Set.univ Set.univ)
    (hdepth : P.depth ≤ c) :
    (ε₀ - 2 * ε) * √((k : ℝ) ^ (d + 1)) ≤ (2 : ℝ) ^ c := by
  refine PublicCoin.patternFun_ecomplexity_lower_bound_of_not_isApproxByDegree hk hε₀ hnot
    hsol.toPublicCoin ?_
  calc P.toPublicCoin.depth ≤ P.depth := PrivateCoin.depth_toPublicCoin_le P
    _ ≤ c := Nat.cast_le.mpr hdepth

/-! ### Smooth-dual lifting to sign-rank and unbounded-error communication -/

/-- **Robust smooth-dual pattern-matrix sign-rank lower bound** [Sherstov2011PatternMatrix]
[RazborovSherstov2010]: for any `f : (Fin n → Bool) → Bool`, any `ψ : (Fin n → Bool) → ℝ` with
vanishing Fourier coefficients on sets of size `< d`, any `k ≥ 1`, and any margin `μ : ℝ`:
`μ ≤ ((𝔼 |ψ|) / √(k ^ d) + 𝔼 max 0 (μ - (-1)^{f z} ψ z)) · signRank (patternFun n k f)`. -/
theorem signRank_patternFun_robust {n k d : ℕ} (hk : 1 ≤ k)
    (f : (Fin n → Bool) → Bool) (ψ : (Fin n → Bool) → ℝ) (μ : ℝ)
    (hdeg : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0) :
    μ ≤ ((𝔼 z : Fin n → Bool, |ψ z|) / √((k : ℝ) ^ d) +
        𝔼 z : Fin n → Bool, max 0 (μ - signVal (f z) * ψ z)) *
      signRank (patternFun n k f) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  let X := Fin n → Fin k → Bool
  let Y := (Fin n → Fin k) × (Fin n → Bool)
  let M := patternMatrix n k ψ
  let B : ℝ := (𝔼 z : Fin n → Bool, |ψ z|) / √((k : ℝ) ^ d)
  set N : ℝ := √((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) with hN_def
  have hN_pos : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hspec_max : patternSpectralMax n k ψ ≤ B :=
    patternSpectralMax_le_of_pure_high_degree (d := d) hk ψ hdeg
  have hforster := mul_card_mul_card_le_add_mul_signRank (patternFun n k f) M (μ := μ)
    (lam := N * B)
    (fun p q => by
      have hbil := abs_sum_mul_patternMatrix_le hk ψ p q
      refine hbil.trans ?_
      have h1 : N * patternSpectralMax n k ψ ≤ N * B :=
        mul_le_mul_of_nonneg_left hspec_max hN_pos.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  obtain ⟨hcardX, hcardY⟩ := card_patternSides_real n k
  have hXY : (Fintype.card X : ℝ) * Fintype.card Y = (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n := by
    rw [hcardX, hcardY]
  have hXY_pos : (0 : ℝ) < (2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n := by positivity
  have hsqrtXY : √((Fintype.card X : ℝ) * Fintype.card Y) = N := by rw [hXY]
  have hdef : ∑ x : Fin n → Fin k → Bool, ∑ y : (Fin n → Fin k) × (Fin n → Bool),
        max 0 (μ - signMatrix ℝ (patternFun n k f) x y * M x y) =
      ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) *
        𝔼 z : Fin n → Bool, max 0 (μ - signVal (f z) * ψ z) := by
    have hcongr : (∑ x : Fin n → Fin k → Bool, ∑ y : (Fin n → Fin k) × (Fin n → Bool),
          max 0 (μ - signMatrix ℝ (patternFun n k f) x y * M x y)) =
        ∑ x : Fin n → Fin k → Bool, ∑ y : (Fin n → Fin k) × (Fin n → Bool),
          (fun z => max 0 (μ - signVal (f z) * ψ z)) (patternProj x y) :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
        dsimp only [M]
        rw [signMatrix_apply_eq_signVal, patternFun, patternMatrix, Matrix.of_apply]
    rw [hcongr, sum_patternProj (n := n) (k := k)
        (fun z => max 0 (μ - signVal (f z) * ψ z)),
      expect_eq_sum_div_card, card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have hNN : N * B * N = ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * B := by
    rw [mul_right_comm, Real.mul_self_sqrt hXY_pos.le]
  rw [hsqrtXY, hdef, hNN, mul_assoc μ, hXY] at hforster
  have hforster' : ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) * μ ≤
      ((2 : ℝ) ^ (n * k) * (2 * (k : ℝ)) ^ n) *
        ((B + 𝔼 z : Fin n → Bool, max 0 (μ - signVal (f z) * ψ z)) *
          signRank (patternFun n k f)) := by
    linarith
  exact le_of_mul_le_mul_left hforster' hXY_pos

/-- **Smooth-dual pattern-matrix sign-rank lifting** via Forster's theorem (`Forster.lean`):
if `ψ` is orthogonal to degree `< d`, `ℓ¹`-normalized (`∑ z, |ψ z| = 1`), and agrees in sign
with `f` with pointwise margin `δ / 2 ^ n ≤ signVal (f z) * ψ z`, then
`δ * √(k ^ d) ≤ signRank (patternFun n k f)`. -/
theorem signRank_patternFun_ge_of_smooth_dual {n k d : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (f : (Fin n → Bool) → Bool) (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1)
    (hmargin : ∀ z, δ / (2 : ℝ) ^ n ≤ signVal (f z) * ψ z) :
    δ * √((k : ℝ) ^ d) ≤ (signRank (patternFun n k f) : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hrob := signRank_patternFun_robust hk f ψ (δ / (2 : ℝ) ^ n) horth
  have hexp_abs : (𝔼 z : Fin n → Bool, |ψ z|) = 1 / (2 : ℝ) ^ n := by
    rw [expect_eq_sum_div_card, hl1, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hexp_def :
      (𝔼 z : Fin n → Bool, max 0 (δ / (2 : ℝ) ^ n - signVal (f z) * ψ z)) = 0 := by
    rw [expect_eq_sum_div_card, sum_eq_zero fun z _ =>
      max_eq_left (sub_nonpos.2 (hmargin z)), zero_div]
  rw [hexp_abs, hexp_def, add_zero] at hrob
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsqrt : (0 : ℝ) < √((k : ℝ) ^ d) := Real.sqrt_pos.mpr (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hrob (mul_pos h2n hsqrt).le
  have hlhs : δ / (2 : ℝ) ^ n * ((2 : ℝ) ^ n * √((k : ℝ) ^ d)) = δ * √((k : ℝ) ^ d) := by
    field_simp
  have hrhs : 1 / (2 : ℝ) ^ n / √((k : ℝ) ^ d) * (signRank (patternFun n k f) : ℝ) *
      ((2 : ℝ) ^ n * √((k : ℝ) ^ d)) = (signRank (patternFun n k f) : ℝ) := by
    field_simp
  linarith

/-- **Smooth-dual pattern-matrix unbounded-error (`UPP`) lower bound** via Forster + Paturi–Simon:
if `f` admits a `δ`-smooth dual of pure high degree `≥ d` and `(r : ℝ) ≤ δ * √(k ^ d)`, then
`⌈log₂ r⌉ ≤ PrivateCoin.uppComplexityFun (patternFun n k f)`. -/
theorem uppComplexityFun_patternFun_ge_of_smooth_dual {n k d : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (f : (Fin n → Bool) → Bool) (ψ : (Fin n → Bool) → ℝ)
    (horth : ∀ S : Finset (Fin n), #S < d → fourierCoeff ψ S = 0)
    (hl1 : ∑ z, |ψ z| = 1)
    (hmargin : ∀ z, δ / (2 : ℝ) ^ n ≤ signVal (f z) * ψ z)
    {r : ℕ} (hr : (r : ℝ) ≤ δ * √((k : ℝ) ^ d)) :
    (Nat.clog 2 r : ℕ∞) ≤ PrivateCoin.uppComplexityFun (patternFun n k f) := by
  have hsr : r ≤ signRank (patternFun n k f) := by
    have hreal : (r : ℝ) ≤ (signRank (patternFun n k f) : ℝ) :=
      hr.trans (signRank_patternFun_ge_of_smooth_dual hk f ψ horth hl1 hmargin)
    exact_mod_cast hreal
  exact (Nat.cast_le.mpr (Nat.clog_mono_right 2 hsr)).trans
    (PrivateCoin.clog_signRank_le_uppComplexityFun (patternFun n k f))

/-! ### Explicit separations: Minsky–Papert tribes (`AC⁰`) and parity -/

private theorem patternFun_four_publicCoin_lower_bound_of_dual {n d s : ℕ} (hd : 1 ≤ d)
    {γ ε : ℝ} {f : (Fin n → Bool) → Bool} {ψ : (Fin n → Bool) → ℝ}
    (hdual : IsDualPoly (d - 1) γ f ψ) (hgap : 1 ≤ (2 : ℝ) ^ s * (γ - 2 * ε)) :
    ((d - s : ℕ) : ℕ∞) ≤ PublicCoin.ecomplexityFun ε (patternFun n 4 f) := by
  rw [PublicCoin.ecomplexityFun, PublicCoin.le_ecomplexity_iff]
  intro μ hsol
  by_cases hfin : μ.depth = ⊤
  · simp [hfin]
  · obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hfin
    rw [← hc, Nat.cast_le]
    have hlb := PublicCoin.patternFun_ecomplexity_lower_bound (k := 4) (by omega) hdual hsol
      (by rw [hc])
    rw [show d - 1 + 1 = d by omega, sqrt_four_pow] at hlb
    have hpow : (2 : ℝ) ^ (d - s) ≤ (2 : ℝ) ^ c := by
      rcases lt_or_ge d s with hlt | hge
      · rw [Nat.sub_eq_zero_of_le hlt.le, pow_zero]
        exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      · have hmul := mul_le_mul_of_nonneg_right hgap (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d - s))
        have h2 : (2 : ℝ) ^ s * (2 : ℝ) ^ (d - s) = (2 : ℝ) ^ d := by
          rw [← pow_add, Nat.add_sub_cancel' hge]
        have h3 : (2 : ℝ) ^ s * (γ - 2 * ε) * (2 : ℝ) ^ (d - s) = (γ - 2 * ε) * (2 : ℝ) ^ d := by
          calc (2 : ℝ) ^ s * (γ - 2 * ε) * (2 : ℝ) ^ (d - s)
              = (γ - 2 * ε) * ((2 : ℝ) ^ s * (2 : ℝ) ^ (d - s)) := by ring
            _ = (γ - 2 * ε) * (2 : ℝ) ^ d := by rw [h2]
        linarith
    exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (by exact_mod_cast hpow)

/-- **Explicit `AC⁰` randomized communication lower bound (public-coin)** via Minsky–Papert tribes
and Sherstov's pattern matrix method: for every `m ≥ 1`, the `(4 * m ^ 3, 4)`-pattern function of
`BitString.tribes (4 * m ^ 2) m` has `1 / 3`-error public-coin communication complexity at least
`m - 3` (`(m - 3 : ℕ) ≤ PublicCoin.ecomplexityFun (1 / 3) ...`, i.e., `Ω(N ^ (1 / 3))` in the
number of input bits `N = 16 * m ^ 3`). -/
theorem patternFun_tribes_publicCoin_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    ((m - 3 : ℕ) : ℕ∞) ≤
      PublicCoin.ecomplexityFun (1 / 3)
        (patternFun (m * (4 * m ^ 2)) 4 (BitString.tribes (4 * m ^ 2) m)) := by
  obtain ⟨ψ, hdual, _⟩ := exists_isDualPoly_of_not_isApproxByDegree (d := m - 1) (ε := 5 / 6)
    (by norm_num) (not_isApproxByDegree_of_not_isPTF (by norm_num)
      (not_isPTF_minskyPapert_of_lt (m := m) (by omega)))
  exact patternFun_four_publicCoin_lower_bound_of_dual hm hdual (by norm_num)

/-- **Explicit `AC⁰` randomized communication lower bound (private-coin)**: the same
`Ω(N ^ (1 / 3))` lower bound holds for private-coin randomized protocols. -/
theorem patternFun_tribes_privateCoin_lower_bound (m : ℕ) (hm : 1 ≤ m) :
    ((m - 3 : ℕ) : ℕ∞) ≤
      PrivateCoin.ecomplexityFun (1 / 3)
        (patternFun (m * (4 * m ^ 2)) 4 (BitString.tribes (4 * m ^ 2) m)) :=
  (patternFun_tribes_publicCoin_lower_bound m hm).trans (PublicCoin.ecomplexity_le_privateCoin ..)

/-- Exact smooth dual polynomial for `Cslib.parity n`: `ψ z = signVal (parity n z) / 2 ^ n`. -/
private theorem isDualPoly_parity (n : ℕ) :
    let ψ : (Fin n → Bool) → ℝ := fun z => signVal (Cslib.parity n z) / (2 : ℝ) ^ n
    (∀ S : Finset (Fin n), #S < n → fourierCoeff ψ S = 0) ∧
    (∑ z, |ψ z| = 1) ∧
    (∀ z, (1 : ℝ) / (2 : ℝ) ^ n ≤ signVal (Cslib.parity n z) * ψ z) ∧
    (1 ≤ ∑ z, ψ z * signVal (Cslib.parity n z)) := by
  intro ψ
  have hpar (z : Fin n → Bool) : signVal (Cslib.parity n z) = chi ℝ Finset.univ z := by
    rw [Cslib.parity, chi_eq_neg_one_pow_parityOn, signVal_eq_neg_one_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    have hne : Finset.univ ≠ S := fun h => by rw [← h, card_univ, Fintype.card_fin] at hS; omega
    have h1 := expect_chi_mul_chi (Finset.univ : Finset (Fin n)) S
    rw [ite_eq_right hne] at h1
    have hrew : fourierCoeff ψ S =
        ((2 : ℝ) ^ n)⁻¹ * 𝔼 z : Fin n → Bool, chi ℝ Finset.univ z * chi ℝ S z := by
      rw [fourierCoeff, Finset.mul_expect]
      refine Finset.expect_congr rfl fun z _ => by simp only [ψ, hpar, div_eq_inv_mul, mul_assoc]
    rw [hrew, h1, mul_zero]
  · have hterm (z : Fin n → Bool) : |ψ z| = 1 / (2 : ℝ) ^ n := by
      simp only [ψ, abs_div, abs_signVal, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    simp [hterm]
  · intro z
    simp only [ψ, mul_div_assoc', signVal_mul_self]
    exact le_rfl
  · have hterm (z : Fin n → Bool) : ψ z * signVal (Cslib.parity n z) = 1 / (2 : ℝ) ^ n := by
      simp only [ψ, div_mul_eq_mul_div, signVal_mul_self]
    simp [hterm]

/-- **Linear bounded-error randomized lower bound for `patternFun n 4 (parity n)`**: for every
`n ≥ 1`, `n - 2 ≤ PublicCoin.ecomplexityFun (1 / 3) (patternFun n 4 (parity n))`. -/
theorem patternFun_parity_publicCoin_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    ((n - 2 : ℕ) : ℕ∞) ≤
      PublicCoin.ecomplexityFun (1 / 3) (patternFun n 4 (Cslib.parity n)) := by
  obtain ⟨horth, hl1, _, hcorr⟩ := isDualPoly_parity n
  exact patternFun_four_publicCoin_lower_bound_of_dual hn
    ⟨fun S hS => horth S (by omega), hl1, hcorr⟩ (by norm_num)

/-- **Exponential sign-rank lower bound for `patternFun n 4 (parity n)`**:
`2 ^ n ≤ signRank (patternFun n 4 (parity n))`. -/
theorem signRank_patternFun_parity_ge (n : ℕ) :
    2 ^ n ≤ signRank (patternFun n 4 (Cslib.parity n)) := by
  obtain ⟨horth, hl1, hmargin, _⟩ := isDualPoly_parity n
  have h := signRank_patternFun_ge_of_smooth_dual (k := 4) (d := n) (δ := 1) (by omega)
    (Cslib.parity n) (fun z => signVal (Cslib.parity n z) / (2 : ℝ) ^ n) horth hl1 hmargin
  rw [one_mul, sqrt_four_pow] at h
  exact_mod_cast h

/-- **Linear unbounded-error (`UPP`) communication lower bound for `patternFun n 4 (parity n)`**:
`n ≤ PrivateCoin.uppComplexityFun (patternFun n 4 (parity n))`. -/
theorem uppComplexityFun_patternFun_parity_ge (n : ℕ) :
    (n : ℕ∞) ≤ PrivateCoin.uppComplexityFun (patternFun n 4 (Cslib.parity n)) := by
  have hsr := signRank_patternFun_parity_ge n
  have hclog : n ≤ Nat.clog 2 (signRank (patternFun n 4 (Cslib.parity n))) :=
    calc n = Nat.clog 2 (2 ^ n) := (Nat.clog_pow 2 n (by omega)).symm
      _ ≤ Nat.clog 2 (signRank (patternFun n 4 (Cslib.parity n))) := Nat.clog_mono_right 2 hsr
  exact (Nat.cast_le.mpr hclog).trans
    (PrivateCoin.clog_signRank_le_uppComplexityFun (patternFun n 4 (Cslib.parity n)))

end Cslib.Communication
