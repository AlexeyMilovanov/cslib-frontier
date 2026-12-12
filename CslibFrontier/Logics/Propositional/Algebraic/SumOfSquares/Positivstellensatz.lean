/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Basic
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivstellensatz refutations with inequalities

A **Positivstellensatz refutation** of the inequality constraints `f ≥ 0`, `f ∈ I`, and the
equations `g = 0`, `g ∈ E`, over an ordered commutative ring `R` is an identity

`∑ⱼ hⱼ gⱼ + ∑ₖ cₖ sₖ ² ∏_{f ∈ Sₖ} f = -1`

with `gⱼ ∈ E`, finite sets `Sₖ ⊆ I` and weights `cₖ ≥ 0`. No common solution of the constraints
can exist, since the left-hand side is nonnegative there
(`Psatz.RefutableInDegree.not_exists_eval`). Degree is counted per summand: a refutation has
**degree at most `d`** (`Psatz.Refutation I E d`) when every `hⱼ gⱼ` has total degree at most `d`
and every summand has formal degree `2 deg sₖ + ∑_{f ∈ Sₖ} deg f` at most `d`
(`Psatz.Summand.degree`). The formal degree bounds the total degree
(`Psatz.Summand.totalDegree_toPoly_le`), and over a domain it is the total degree of every nonzero
summand (`Psatz.Summand.totalDegree_toPoly`).

This is the degree-`d` sum-of-squares refutation of [Barak and Steurer, lecture "The sos
algorithm over general domains", Definition 1 and the remark after Theorem 2][BarakSteurer2016],
with each sum of squares `p_S` written as a sum of weighted squares, and with equations added. That
definition has inequalities only. Writing `g = 0` there as the pair `g ≥ 0`, `-g ≥ 0`, every
summand that contains one of the two is a multiple `h g` of degree at most `d`, an equation term
here. Equation terms allow a multiplier `h` of any sign, as in `SOS.Refutation`, and a
sum-of-squares refutation of equations is the case without inequality factors
(`SOS.RefutableInDegree.psatz`, `Psatz.refutableInDegree_empty_iff`). The degree bound of Barak
and Steurer is on the total degree of `p_S ∏_{f ∈ S} f`. The formal degree here is at least that,
and the two agree on nonzero summands over a domain.

The dual objects are **pseudo-expectations** (`Psatz.PseudoExpectation I E d`): linear maps `Ẽ`
with `Ẽ 1 = 1`, `Ẽ (s ^ 2 ∏_{f ∈ S} f) ≥ 0` for finite `S ⊆ I` of formal degree at most `d`,
and `Ẽ (q g) = 0` for `g ∈ E` whenever `deg (q g) ≤ d`. This is the formal expectation of a
degree-`d` pseudo-distribution that satisfies the constraints [Barak and Steurer, lecture "The sos
algorithm over general domains", Definitions 5 and 7 with `ℓ = 0`][BarakSteurer2016], given
directly as a linear functional. Applying `Ẽ` to a refutation gives `0 + (nonnegative) = -1`, so
**a degree-`d` pseudo-expectation rules out degree-`d` refutations**
(`Psatz.PseudoExpectation.not_refutableInDegree`). This is the easy direction of the duality
[Barak and Steurer, lecture "The sos algorithm over general domains", Theorem 8, case
`f = -1`][BarakSteurer2016]. Evaluation at a point that satisfies the inequalities and makes the
equations vanish is a pseudo-expectation (`Psatz.PseudoExpectation.ofEval`). The converse direction
over `ℝ` (general-domain closure duality in finitely many variables, and order-unit / Archimedean
duality over arbitrary variable sets) is formalized in
`CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.Duality`, built around the degree-`d`
Positivstellensatz cone (`Psatz.cone`).

## Main definitions

* `Cslib.Logic.PL.SOS.Psatz.Summand`: a summand `c · s ^ 2 · ∏_{f ∈ S} f`.
* `Cslib.Logic.PL.SOS.Psatz.Refutation`: Positivstellensatz refutations of degree at most `d`.
* `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree`: a refutation of degree at most `d` exists.
* `Cslib.Logic.PL.SOS.Psatz.cone`: the degree-`≤ d` Positivstellensatz cone.
* `Cslib.Logic.PL.SOS.Psatz.PseudoExpectation`: pseudo-expectations of degree `d`.
* `Cslib.Logic.PL.SOS.Psatz.booleanAxioms`, `Cslib.Logic.PL.SOS.Psatz.boxIneqs`: the Boolean
  axioms `xᵥ ² - xᵥ = 0` and `0/1` box inequalities `xᵥ ≥ 0`, `1 - xᵥ ≥ 0`.

## Main results

* `Cslib.Logic.PL.SOS.Psatz.PseudoExpectation.nonneg_of_mem_cone`,
  `Cslib.Logic.PL.SOS.Psatz.PseudoExpectation.not_refutableInDegree`: a degree-`d`
  pseudo-expectation is nonnegative on `cone I E d` and rules out refutations of degree at most `d`.
* `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree.not_exists_eval`: soundness.
* `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree.of_sum`: building refutations from finite
  families.
* `Cslib.Logic.PL.SOS.RefutableInDegree.psatz`,
  `Cslib.Logic.PL.SOS.Psatz.refutableInDegree_empty_iff`: sum-of-squares refutations of equations
  are the refutations without inequality factors.
* `Cslib.Logic.PL.SOS.Psatz.eq_zero_of_totalDegree_mul_le_one`: every multiple of a Boolean axiom
  of total degree at most `1` is zero.

## References

* [B. Barak, D. Steurer, *Proofs, beliefs, and algorithms through the lens of sum-of-squares*,
  lecture notes][BarakSteurer2016]
-/

public section

namespace Cslib.Logic.PL.SOS.Psatz

open MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- One **summand** `c · s ^ 2 · ∏_{f ∈ S} f` of a Positivstellensatz refutation: a finite set `S`
of inequality constraints, a weight `c` and a polynomial `s`. -/
structure Summand (σ R : Type*) [CommRing R] where
  /-- The set `S` of inequality constraints multiplied together. -/
  factors : Finset (MvPolynomial σ R)
  /-- The weight `c`, nonnegative in a refutation. -/
  weight : R
  /-- The polynomial `s` that is squared. -/
  base : MvPolynomial σ R

namespace Summand

/-- The polynomial `c · s ^ 2 · ∏_{f ∈ S} f` of a summand. -/
noncomputable def toPoly (t : Summand σ R) : MvPolynomial σ R :=
  C t.weight * t.base ^ 2 * ∏ f ∈ t.factors, f

theorem toPoly_def (t : Summand σ R) :
    t.toPoly = C t.weight * t.base ^ 2 * ∏ f ∈ t.factors, f := by
  rw [toPoly]

/-- The formal degree `2 deg s + ∑_{f ∈ S} deg f` of a summand. -/
def degree (t : Summand σ R) : ℕ :=
  2 * t.base.totalDegree + ∑ f ∈ t.factors, f.totalDegree

theorem degree_def (t : Summand σ R) :
    t.degree = 2 * t.base.totalDegree + ∑ f ∈ t.factors, f.totalDegree := by
  rw [degree]

/-- The formal degree of a summand bounds the total degree of its polynomial. -/
theorem totalDegree_toPoly_le (t : Summand σ R) : t.toPoly.totalDegree ≤ t.degree := by
  rw [toPoly, degree]
  total_degree

/-- Over a domain, the formal degree of a summand with nonzero weight, base and factors is the total
degree of its polynomial. -/
theorem totalDegree_toPoly [IsDomain R] (t : Summand σ R) (hc : t.weight ≠ 0) (hs : t.base ≠ 0)
    (hS : (0 : MvPolynomial σ R) ∉ t.factors) : t.toPoly.totalDegree = t.degree := by
  classical
  have hprod (S : Finset (MvPolynomial σ R)) (h0 : (0 : MvPolynomial σ R) ∉ S) :
      (∏ f ∈ S, f).totalDegree = ∑ f ∈ S, f.totalDegree := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.mem_insert, not_or] at h0
      rw [Finset.prod_insert ha, Finset.sum_insert ha, totalDegree_mul_of_isDomain (Ne.symm h0.1)
        (Finset.prod_ne_zero_iff.2 fun f hf h => h0.2 (h ▸ hf)), ih h0.2]
  have hc' : (C t.weight : MvPolynomial σ R) ≠ 0 := C_ne_zero.2 hc
  rw [toPoly, degree, totalDegree_mul_of_isDomain (mul_ne_zero hc' (pow_ne_zero 2 hs))
    (Finset.prod_ne_zero_iff.2 fun f hf h => hS (h ▸ hf)), totalDegree_mul_of_isDomain hc'
    (pow_ne_zero 2 hs), totalDegree_C, sq, totalDegree_mul_of_isDomain hs hs, hprod _ hS]
  ring

private theorem prod_inter_sq_mul_symmDiff [DecidableEq (MvPolynomial σ R)]
    (S₁ S₂ : Finset (MvPolynomial σ R)) :
    (∏ f ∈ S₁, f) * (∏ f ∈ S₂, f) =
      (∏ f ∈ S₁ ∩ S₂, f) ^ 2 * ∏ f ∈ symmDiff S₁ S₂, f := by
  have h1 : ∏ f ∈ S₁, f = (∏ f ∈ S₁ ∩ S₂, f) * ∏ f ∈ S₁ \ S₂, f :=
    (Finset.prod_inter_mul_prod_sdiff S₁ S₂ id).symm
  have h2 : ∏ f ∈ S₂, f = (∏ f ∈ S₂ ∩ S₁, f) * ∏ f ∈ S₂ \ S₁, f :=
    (Finset.prod_inter_mul_prod_sdiff S₂ S₁ id).symm
  have hsd : ∏ f ∈ symmDiff S₁ S₂, f = (∏ f ∈ S₁ \ S₂, f) * ∏ f ∈ S₂ \ S₁, f := by
    rw [Finset.symmDiff_def, Finset.prod_union disjoint_sdiff_sdiff]
  rw [h1, h2, hsd, Finset.inter_comm S₂ S₁]
  ring

private theorem deg_inter_symmDiff [DecidableEq (MvPolynomial σ R)]
    (S₁ S₂ : Finset (MvPolynomial σ R)) :
    2 * ∑ f ∈ S₁ ∩ S₂, f.totalDegree + ∑ f ∈ symmDiff S₁ S₂, f.totalDegree =
      ∑ f ∈ S₁, f.totalDegree + ∑ f ∈ S₂, f.totalDegree := by
  have h1 : ∑ f ∈ S₁, f.totalDegree =
      ∑ f ∈ S₁ ∩ S₂, f.totalDegree + ∑ f ∈ S₁ \ S₂, f.totalDegree :=
    (Finset.sum_inter_add_sum_sdiff S₁ S₂ MvPolynomial.totalDegree).symm
  have h2 : ∑ f ∈ S₂, f.totalDegree =
      ∑ f ∈ S₂ ∩ S₁, f.totalDegree + ∑ f ∈ S₂ \ S₁, f.totalDegree :=
    (Finset.sum_inter_add_sum_sdiff S₂ S₁ MvPolynomial.totalDegree).symm
  have hsd : ∑ f ∈ symmDiff S₁ S₂, f.totalDegree =
      ∑ f ∈ S₁ \ S₂, f.totalDegree + ∑ f ∈ S₂ \ S₁, f.totalDegree := by
    rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff]
  rw [h1, h2, hsd, Finset.inter_comm S₂ S₁]
  omega

private noncomputable def mulComb [DecidableEq (MvPolynomial σ R)]
    (t₁ t₂ : Summand σ R) : Summand σ R :=
  ⟨symmDiff t₁.factors t₂.factors, t₁.weight * t₂.weight,
    t₁.base * t₂.base * ∏ f ∈ t₁.factors ∩ t₂.factors, f⟩

private theorem toPoly_mulComb [DecidableEq (MvPolynomial σ R)]
    (t₁ t₂ : Summand σ R) : (t₁.mulComb t₂).toPoly = t₁.toPoly * t₂.toPoly := by
  have hpr := prod_inter_sq_mul_symmDiff t₁.factors t₂.factors
  simp only [mulComb, toPoly_def, map_mul, mul_pow]
  rw [mul_assoc (C t₁.weight * C t₂.weight), mul_assoc (t₁.base ^ 2 * t₂.base ^ 2), ← hpr]
  ring

private theorem degree_mulComb_le [DecidableEq (MvPolynomial σ R)]
    (t₁ t₂ : Summand σ R) : (t₁.mulComb t₂).degree ≤ t₁.degree + t₂.degree := by
  simp only [mulComb, degree_def]
  have hmul : (t₁.base * t₂.base * ∏ f ∈ t₁.factors ∩ t₂.factors, f).totalDegree ≤
      t₁.base.totalDegree + t₂.base.totalDegree +
        ∑ f ∈ t₁.factors ∩ t₂.factors, f.totalDegree := by total_degree
  have hsum := deg_inter_symmDiff t₁.factors t₂.factors
  omega

end Summand

variable [LinearOrder R]

/-- A **Positivstellensatz refutation of degree at most `d`** of the constraints `f ≥ 0`, `f ∈ I`,
and `g = 0`, `g ∈ E`: equation terms, pairs `(h, g)` with `g ∈ E` standing for `h * g`, and
summands `c · s ^ 2 · ∏_{f ∈ S} f` with `S ⊆ I` and `c ≥ 0`, such that
`∑ h * g + ∑ c · s ^ 2 · ∏_{f ∈ S} f = -1`, with every `h * g` of total degree at most `d` and every
summand of formal degree `2 deg s + ∑_{f ∈ S} deg f` at most `d`. -/
structure Refutation (I E : Set (MvPolynomial σ R)) (d : ℕ) where
  /-- The equation terms: a pair `(h, g)` stands for `h * g`. -/
  eqTerms : List (MvPolynomial σ R × MvPolynomial σ R)
  /-- The summands `c · s ^ 2 · ∏_{f ∈ S} f`. -/
  summands : List (Summand σ R)
  /-- The refutation identity. -/
  eq : (eqTerms.map fun p => p.1 * p.2).sum + (summands.map Summand.toPoly).sum = -1
  /-- Every equation term multiplies a member of `E`. -/
  eqTerm_mem : ∀ p ∈ eqTerms, p.2 ∈ E
  /-- Every equation term has total degree at most `d`. -/
  totalDegree_eqTerm_le : ∀ p ∈ eqTerms, (p.1 * p.2).totalDegree ≤ d
  /-- Every summand multiplies members of `I`. -/
  factors_subset : ∀ t ∈ summands, ↑t.factors ⊆ I
  /-- Every weight is nonnegative. -/
  weight_nonneg : ∀ t ∈ summands, 0 ≤ t.weight
  /-- Every summand has formal degree at most `d`. -/
  degree_le : ∀ t ∈ summands, t.degree ≤ d

/-- The constraints have a Positivstellensatz refutation of degree at most `d`. -/
def RefutableInDegree (I E : Set (MvPolynomial σ R)) (d : ℕ) : Prop :=
  Nonempty (Refutation I E d)

/-- `RefutableInDegree I E d` holds exactly when a refutation of degree at most `d` exists. -/
theorem refutableInDegree_iff {I E : Set (MvPolynomial σ R)} {d : ℕ} :
    RefutableInDegree I E d ↔ Nonempty (Refutation I E d) :=
  Iff.rfl

/-- A refutation of degree at most `d` witnesses `RefutableInDegree I E d`. -/
theorem Refutation.refutableInDegree {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (r : Refutation I E d) : RefutableInDegree I E d :=
  ⟨r⟩

/-- Refutability is monotone in the constraints and in the degree. -/
theorem RefutableInDegree.mono {I I' E E' : Set (MvPolynomial σ R)} {d d' : ℕ}
    (h : RefutableInDegree I E d) (hI : I ⊆ I') (hE : E ⊆ E') (hd : d ≤ d') :
    RefutableInDegree I' E' d' :=
  let ⟨r⟩ := h
  ⟨{ r with
    eqTerm_mem := fun p hp => hE (r.eqTerm_mem p hp)
    totalDegree_eqTerm_le := fun p hp => (r.totalDegree_eqTerm_le p hp).trans hd
    factors_subset := fun t ht => (r.factors_subset t ht).trans hI
    degree_le := fun t ht => (r.degree_le t ht).trans hd }⟩

/-- **Building a refutation from finite families**: equation terms `h i * g i` and summands
`t k`. -/
theorem RefutableInDegree.of_sum {I E : Set (MvPolynomial σ R)} {d : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] (h g : ι → MvPolynomial σ R) (t : κ → Summand σ R)
    (hg : ∀ i, g i ∈ E) (hgd : ∀ i, (h i * g i).totalDegree ≤ d)
    (ht : ∀ k, ↑(t k).factors ⊆ I) (hw : ∀ k, 0 ≤ (t k).weight) (hd : ∀ k, (t k).degree ≤ d)
    (heq : ∑ i, h i * g i + ∑ k, (t k).toPoly = -1) : RefutableInDegree I E d := by
  refine ⟨⟨Finset.univ.toList.map fun i => (h i, g i), Finset.univ.toList.map t, ?_, ?_, ?_, ?_,
    ?_, ?_⟩⟩
  · rw [List.map_map, List.map_map, ← heq]
    simp only [Function.comp_def, Finset.sum_map_toList]
  all_goals simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  all_goals rintro _ ⟨i, rfl⟩
  exacts [hg i, hgd i, ht i, hw i, hd i]

/-! ### The Positivstellensatz cone of degree at most `d` -/

/-- The **Positivstellensatz cone** of degree at most `d`: polynomials representable as a finite sum
of degree-`≤ d` multiples of equations `g ∈ E` and nonnegative weighted summands
`c · s ^ 2 · ∏_{f ∈ S} f` with `S ⊆ I`, `c ≥ 0`, and formal degree `≤ d`. -/
@[expose] def cone (I E : Set (MvPolynomial σ R)) (d : ℕ) : Set (MvPolynomial σ R) :=
  {p | ∃ (eqTerms : List (MvPolynomial σ R × MvPolynomial σ R))
      (summands : List (Summand σ R)),
    (eqTerms.map fun q => q.1 * q.2).sum + (summands.map Summand.toPoly).sum = p ∧
    (∀ q ∈ eqTerms, q.2 ∈ E) ∧
    (∀ q ∈ eqTerms, (q.1 * q.2).totalDegree ≤ d) ∧
    (∀ t ∈ summands, ↑t.factors ⊆ I) ∧
    (∀ t ∈ summands, 0 ≤ t.weight) ∧
    (∀ t ∈ summands, t.degree ≤ d)}

section Cone

variable {I E : Set (MvPolynomial σ R)} {d : ℕ}

/-- A polynomial `-1` lies in `cone I E d` exactly when `(I, E)` has a Positivstellensatz
refutation of degree at most `d`. -/
theorem neg_one_mem_cone_iff :
    (-1 : MvPolynomial σ R) ∈ cone I E d ↔ RefutableInDegree I E d := by
  rw [refutableInDegree_iff]
  constructor
  · rintro ⟨eqTerms, summands, heq, heqM, heqD, hfac, hw, hdeg⟩
    exact ⟨⟨eqTerms, summands, heq, heqM, heqD, hfac, hw, hdeg⟩⟩
  · rintro ⟨r⟩
    exact ⟨r.eqTerms, r.summands, r.eq, r.eqTerm_mem, r.totalDegree_eqTerm_le,
      r.factors_subset, r.weight_nonneg, r.degree_le⟩

/-- Zero lies in `cone I E d`. -/
theorem zero_mem_cone : (0 : MvPolynomial σ R) ∈ cone I E d :=
  ⟨[], [], by simp, by simp, by simp, by simp, by simp, by simp⟩

/-- `cone I E d` is closed under addition. -/
theorem add_mem_cone {p q : MvPolynomial σ R} (hp : p ∈ cone I E d) (hq : q ∈ cone I E d) :
    p + q ∈ cone I E d := by
  obtain ⟨e₁, s₁, h₁, he₁, hd₁, hf₁, hw₁, hsd₁⟩ := hp
  obtain ⟨e₂, s₂, h₂, he₂, hd₂, hf₂, hw₂, hsd₂⟩ := hq
  refine ⟨e₁ ++ e₂, s₁ ++ s₂, ?_,
    fun x hx => (List.mem_append.1 hx).elim (he₁ x) (he₂ x),
    fun x hx => (List.mem_append.1 hx).elim (hd₁ x) (hd₂ x),
    fun t ht => (List.mem_append.1 ht).elim (hf₁ t) (hf₂ t),
    fun t ht => (List.mem_append.1 ht).elim (hw₁ t) (hw₂ t),
    fun t ht => (List.mem_append.1 ht).elim (hsd₁ t) (hsd₂ t)⟩
  simp only [List.map_append, List.sum_append, ← h₁, ← h₂]
  ring

/-- Every finite sum of members of `cone I E d` lies in `cone I E d`. -/
theorem sum_mem_cone {α : Type*} (s : Finset α) {f : α → MvPolynomial σ R}
    (hf : ∀ i ∈ s, f i ∈ cone I E d) : ∑ i ∈ s, f i ∈ cone I E d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_mem_cone]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_cone (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Every list sum of members of `cone I E d` lies in `cone I E d`. -/
theorem list_sum_mem_cone {L : List (MvPolynomial σ R)}
    (hL : ∀ p ∈ L, p ∈ cone I E d) : L.sum ∈ cone I E d := by
  induction L with
  | nil => simp [zero_mem_cone]
  | cons p L ih =>
    rw [List.sum_cons]
    exact add_mem_cone (hL p List.mem_cons_self) (ih fun q hq => hL q (List.mem_cons_of_mem _ hq))

/-- Every single valid summand lies in `cone I E d`. -/
theorem summand_toPoly_mem_cone {t : Summand σ R} (hfac : ↑t.factors ⊆ I)
    (hw : 0 ≤ t.weight) (hdeg : t.degree ≤ d) : t.toPoly ∈ cone I E d :=
  ⟨[], [t], by simp, by simp, by simp, by simpa using hfac, by simpa using hw, by simpa using hdeg⟩

/-- Every degree-`≤ d` multiple `h * g` of an equation `g ∈ E` lies in `cone I E d`. -/
theorem mul_mem_cone_of_mem_E {h g : MvPolynomial σ R} (hg : g ∈ E)
    (hdeg : (h * g).totalDegree ≤ d) : h * g ∈ cone I E d :=
  ⟨[(h, g)], [], by simp, by simpa using hg, by simpa using hdeg, by simp, by simp, by simp⟩

/-- `cone I E d` is closed under multiplication by nonnegative scalars. -/
theorem smul_mem_cone [IsOrderedRing R] {c : R} (hc : 0 ≤ c) {p : MvPolynomial σ R}
    (hp : p ∈ cone I E d) : c • p ∈ cone I E d := by
  obtain ⟨eqs, sums, rfl, heM, heD, hsF, hsW, hsD⟩ := hp
  rw [smul_eq_C_mul, mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine add_mem_cone (list_sum_mem_cone ?_) (list_sum_mem_cone ?_)
  · simp only [List.forall_mem_map]
    intro q hq
    rw [← mul_assoc]
    exact mul_mem_cone_of_mem_E (heM q hq) <| by
      rw [mul_assoc]
      total_degree [heD q hq]
  · simp only [List.forall_mem_map]
    intro t ht
    have hpoly : C c * t.toPoly = (⟨t.factors, c * t.weight, t.base⟩ : Summand σ R).toPoly := by
      simp only [Summand.toPoly_def, map_mul]
      ring
    rw [hpoly]
    exact summand_toPoly_mem_cone (hsF t ht) (mul_nonneg hc (hsW t ht))
      (by simpa [Summand.degree_def] using hsD t ht)

/-- `cone` is monotone in `I`, `E`, and `d`. -/
theorem cone_mono {I I' E E' : Set (MvPolynomial σ R)} {d d' : ℕ}
    (hI : I ⊆ I') (hE : E ⊆ E') (hd : d ≤ d') : cone I E d ⊆ cone I' E' d' := by
  rintro p ⟨eqs, sums, heq, heM, heD, hsF, hsW, hsD⟩
  exact ⟨eqs, sums, heq, fun q hq => hE (heM q hq), fun q hq => (heD q hq).trans hd,
    fun t ht => (hsF t ht).trans hI, hsW, fun t ht => (hsD t ht).trans hd⟩

/-- Every weighted square `C c * s ^ 2` with `c ≥ 0` and `2 * s.totalDegree ≤ d` lies in
`cone I E d`. -/
theorem nonneg_mul_sq_mem_cone {c : R} (hc : 0 ≤ c) {s : MvPolynomial σ R}
    (hs : 2 * s.totalDegree ≤ d) : C c * s ^ 2 ∈ cone I E d := by
  simpa [Summand.toPoly_def] using
    summand_toPoly_mem_cone (I := I) (E := E) (t := ⟨∅, c, s⟩) (by simp) hc
      (by simpa [Summand.degree_def] using hs)

/-- Every square `s ^ 2` with `2 * s.totalDegree ≤ d` lies in `cone I E d`. -/
theorem sq_mem_cone [IsOrderedRing R] {s : MvPolynomial σ R} (hs : 2 * s.totalDegree ≤ d) :
    s ^ 2 ∈ cone I E d := by
  simpa using nonneg_mul_sq_mem_cone (I := I) (E := E) zero_le_one hs

/-- Every nonnegative constant `C c` (`0 ≤ c`) lies in `cone I E d`. -/
theorem C_nonneg_mem_cone {c : R} (hc : 0 ≤ c) : C c ∈ cone I E d := by
  simpa using nonneg_mul_sq_mem_cone (I := I) (E := E) (d := d) (s := 1) hc (by simp)

/-- `1` lies in `cone I E d`. -/
theorem one_mem_cone [IsOrderedRing R] : (1 : MvPolynomial σ R) ∈ cone I E d := by
  simpa using C_nonneg_mem_cone (σ := σ) (I := I) (E := E) (d := d) (c := 1) zero_le_one

/-- Every member of `I` of total degree at most `d` lies in `cone I E d`. -/
theorem mem_cone_of_mem_I [IsOrderedRing R] {f : MvPolynomial σ R}
    (hf : f ∈ I) (hdeg : f.totalDegree ≤ d) : f ∈ cone I E d := by
  simpa [Summand.toPoly_def] using
    summand_toPoly_mem_cone (I := I) (E := E) (t := ⟨{f}, 1, 1⟩) (by simp [hf]) zero_le_one
      (by simpa [Summand.degree_def] using hdeg)

/-- Multiplying any element of `cone I E d₀` by `s ^ 2` produces an element of
`cone I E (2 * s.totalDegree + d₀)`. -/
theorem sq_mul_mem_cone {d₀ : ℕ} {s p : MvPolynomial σ R} (hp : p ∈ cone I E d₀) :
    s ^ 2 * p ∈ cone I E (2 * s.totalDegree + d₀) := by
  obtain ⟨eqs, sums, rfl, heM, heD, hsF, hsW, hsD⟩ := hp
  rw [mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine add_mem_cone (list_sum_mem_cone ?_) (list_sum_mem_cone ?_)
  · simp only [List.forall_mem_map]
    intro q hq
    rw [← mul_assoc]
    exact mul_mem_cone_of_mem_E (heM q hq) <| by
      rw [mul_assoc]
      total_degree [heD q hq]
  · simp only [List.forall_mem_map]
    intro t ht
    have hpoly : s ^ 2 * t.toPoly = (⟨t.factors, t.weight, s * t.base⟩ : Summand σ R).toPoly := by
      simp only [Summand.toPoly_def]
      ring
    rw [hpoly]
    refine summand_toPoly_mem_cone (hsF t ht) (hsW t ht) ?_
    have htd := hsD t ht
    have hmul := totalDegree_mul s t.base
    simp only [Summand.degree_def] at htd ⊢
    omega

/-- Multiplying any element of `cone I E d₀` by an inequality constraint `f ∈ I` produces an
element of `cone I E (f.totalDegree + d₀)`: summands already containing `f` absorb `f ^ 2` into
`t.base`, while summands missing `f` insert `f` into `t.factors`. -/
theorem mul_mem_cone_of_mem_I {d₀ : ℕ} {f p : MvPolynomial σ R}
    (hf : f ∈ I) (hp : p ∈ cone I E d₀) : f * p ∈ cone I E (f.totalDegree + d₀) := by
  classical
  obtain ⟨eqs, sums, rfl, heM, heD, hsF, hsW, hsD⟩ := hp
  rw [mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine add_mem_cone (list_sum_mem_cone ?_) (list_sum_mem_cone ?_)
  · simp only [List.forall_mem_map]
    intro q hq
    rw [← mul_assoc]
    exact mul_mem_cone_of_mem_E (heM q hq) <| by
      rw [mul_assoc]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add_left (heD q hq) _)
  · simp only [List.forall_mem_map]
    intro t ht
    have htd := hsD t ht
    by_cases hft : f ∈ t.factors
    · have hpoly : f * t.toPoly =
          (⟨t.factors.erase f, t.weight, f * t.base⟩ : Summand σ R).toPoly := by
        simp only [Summand.toPoly_def, mul_pow]
        rw [← Finset.mul_prod_erase t.factors (fun g => g) hft]
        ring
      rw [hpoly]
      refine summand_toPoly_mem_cone
        ((Finset.coe_subset.2 (Finset.erase_subset f t.factors)).trans (hsF t ht)) (hsW t ht) ?_
      simp only [Summand.degree_def] at htd ⊢
      have := totalDegree_mul f t.base
      have := Finset.sum_erase_add t.factors totalDegree hft
      omega
    · have hpoly : f * t.toPoly =
          (⟨insert f t.factors, t.weight, t.base⟩ : Summand σ R).toPoly := by
        simp only [Summand.toPoly_def, Finset.prod_insert hft]
        ring
      rw [hpoly]
      refine summand_toPoly_mem_cone
        (by simp only [Finset.coe_insert, Set.insert_subset_iff]; exact ⟨hf, hsF t ht⟩)
        (hsW t ht) ?_
      simp only [Summand.degree_def] at htd ⊢
      rw [Finset.sum_insert hft]
      omega

/-- Every polynomial in `cone I E d` has total degree at most `d`. -/
theorem totalDegree_le_of_mem_cone {p : MvPolynomial σ R} (hp : p ∈ cone I E d) :
    p.totalDegree ≤ d := by
  obtain ⟨eqs, sums, rfl, _, heD, _, _, hsD⟩ := hp
  rw [← Fin.sum_univ_fun_getElem, ← Fin.sum_univ_fun_getElem]
  have h1 (i : Fin eqs.length) : (eqs[i.val].1 * eqs[i.val].2).totalDegree ≤ d :=
    heD _ (List.getElem_mem i.isLt)
  have h2 (i : Fin sums.length) : sums[i.val].toPoly.totalDegree ≤ d :=
    sums[i.val].totalDegree_toPoly_le.trans (hsD _ (List.getElem_mem i.isLt))
  total_degree [h1, h2]

private theorem summand_mul_mem_cone [IsOrderedRing R] {d₁ d₂ : ℕ} {t₁ : Summand σ R}
    (hf₁ : ↑t₁.factors ⊆ I) (hw₁ : 0 ≤ t₁.weight) (hd₁ : t₁.degree ≤ d₁)
    {q : MvPolynomial σ R} (hq : q ∈ cone I E d₂) :
    t₁.toPoly * q ∈ cone I E (d₁ + d₂) := by
  classical
  obtain ⟨eqs, sums, rfl, heM, heD, hsF, hsW, hsD⟩ := hq
  rw [mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine add_mem_cone
    (list_sum_mem_cone <| List.forall_mem_map.2 fun r hr => ?_)
    (list_sum_mem_cone <| List.forall_mem_map.2 fun t₂ ht₂ => ?_)
  · rw [← mul_assoc]
    exact mul_mem_cone_of_mem_E (heM r hr) <| by
      rw [mul_assoc]
      exact (totalDegree_mul _ _).trans
        (Nat.add_le_add (t₁.totalDegree_toPoly_le.trans hd₁) (heD r hr))
  · rw [← t₁.toPoly_mulComb t₂]
    refine summand_toPoly_mem_cone (fun f hf => ?_) (mul_nonneg hw₁ (hsW t₂ ht₂))
      ((t₁.degree_mulComb_le t₂).trans (Nat.add_le_add hd₁ (hsD t₂ ht₂)))
    rcases Finset.mem_symmDiff.1 hf with ⟨h, _⟩ | ⟨h, _⟩
    exacts [hf₁ h, hsF t₂ ht₂ h]

/-- `cone` is closed under multiplication: multiplying elements of `cone I E d₁` and
`cone I E d₂` produces an element of `cone I E (d₁ + d₂)`. -/
theorem mul_mem_cone [IsOrderedRing R] {d₁ d₂ : ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ cone I E d₁) (hq : q ∈ cone I E d₂) : p * q ∈ cone I E (d₁ + d₂) := by
  obtain ⟨eqs, sums, rfl, heM, heD, hsF, hsW, hsD⟩ := hp
  rw [add_mul, ← List.sum_map_mul_right, ← List.sum_map_mul_right]
  refine add_mem_cone
    (list_sum_mem_cone <| List.forall_mem_map.2 fun r hr => ?_)
    (list_sum_mem_cone <| List.forall_mem_map.2 fun t ht =>
      summand_mul_mem_cone (hsF t ht) (hsW t ht) (hsD t ht) hq)
  rw [mul_right_comm]
  exact mul_mem_cone_of_mem_E (heM r hr) <| by
    rw [← mul_right_comm]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (heD r hr) (totalDegree_le_of_mem_cone hq))

/-- Every finite product of members of `cone I E (d i)` lies in `cone I E (∑ i ∈ s, d i)`. -/
theorem prod_mem_cone [IsOrderedRing R] {α : Type*} (s : Finset α) (d : α → ℕ)
    {f : α → MvPolynomial σ R} (hf : ∀ i ∈ s, f i ∈ cone I E (d i)) :
    ∏ i ∈ s, f i ∈ cone I E (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_cone
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_cone (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- If every monomial `m` in `p.support` admits a two-sided cone bound
`C M₀ ± monomial m 1 ∈ cone I E d`, then `p` is bounded above in `cone I E d` by some nonnegative
constant `C M`. -/
theorem exists_nonneg_const_sub_mem_cone_of_monomial_two_sided [IsOrderedRing R]
    {p : MvPolynomial σ R}
    (hmon : ∀ m ∈ p.support,
      ∃ M₀ : R, C M₀ + monomial m 1 ∈ cone I E d ∧ C M₀ - monomial m 1 ∈ cone I E d) :
    ∃ M : R, 0 ≤ M ∧ C M - p ∈ cone I E d := by
  classical
  have hterm (m : σ →₀ ℕ) (hm : m ∈ p.support) :
      ∃ M : R, C M - p.coeff m • monomial m 1 ∈ cone I E d := by
    obtain ⟨M₀, hpos, hneg⟩ := hmon m hm
    rcases le_total 0 (p.coeff m) with hc | hc
    · refine ⟨p.coeff m * M₀, ?_⟩
      rw [show C (p.coeff m * M₀) - p.coeff m • monomial m 1 =
          p.coeff m • (C M₀ - monomial m 1) by simp only [smul_sub, smul_eq_C_mul, map_mul]]
      exact smul_mem_cone hc hneg
    · refine ⟨-p.coeff m * M₀, ?_⟩
      rw [show C (-p.coeff m * M₀) - p.coeff m • monomial m 1 =
          (-p.coeff m) • (C M₀ + monomial m 1) by
        simp only [smul_add, smul_eq_C_mul, map_mul, map_neg]; ring]
      exact smul_mem_cone (neg_nonneg.2 hc) hpos
  choose Mf hMf_cone using fun m : p.support => hterm m.val m.property
  let M := ∑ m ∈ p.support.attach, Mf m
  have hM_cone : C M - p ∈ cone I E d := by
    have hdiff : C M - p =
        ∑ m ∈ p.support.attach, (C (Mf m) - p.coeff m.val • monomial m.val 1) := by
      rw [Finset.sum_sub_distrib, map_sum]
      congr 1
      conv_lhs => rw [p.as_sum, ← Finset.sum_attach p.support fun m => monomial m (p.coeff m)]
      exact Finset.sum_congr rfl fun m _ => by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hdiff]
    exact sum_mem_cone _ fun m _ => hMf_cone m
  refine ⟨max M 0, le_max_right M 0, ?_⟩
  rw [show C (max M 0) - p = C (max M 0 - M) + (C M - p) by rw [map_sub]; ring]
  exact add_mem_cone (C_nonneg_mem_cone (sub_nonneg.2 (le_max_left M 0))) hM_cone

private theorem box_monomial_mem_cone [IsOrderedRing R] {m : σ →₀ ℕ}
    (hbox : ∀ v ∈ m.support, X v ∈ I ∧ 1 - X v ∈ I) :
    monomial m (1 : R) ∈ cone I E m.degree ∧ 1 - monomial m (1 : R) ∈ cone I E m.degree := by
  suffices ∀ n (m : σ →₀ ℕ), m.degree = n → (∀ v ∈ m.support, X v ∈ I ∧ 1 - X v ∈ I) →
      monomial m (1 : R) ∈ cone I E n ∧ 1 - monomial m (1 : R) ∈ cone I E n from
    this m.degree m rfl hbox
  intro n
  induction n with
  | zero =>
    intro m hm _
    obtain rfl := (Finsupp.degree_eq_zero_iff m).1 hm
    exact ⟨by simpa using one_mem_cone, by simpa using zero_mem_cone⟩
  | succ n ih =>
    intro m hm hbox
    have hne : m.support.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h => by
      simp [Finsupp.support_eq_empty.1 h] at hm
    obtain ⟨v, hv⟩ := hne
    have h1 : Finsupp.single v 1 ≤ m :=
      Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hv))
    let m' := m - Finsupp.single v 1
    have hm_eq : Finsupp.single v 1 + m' = m := add_tsub_cancel_of_le h1
    have hm'_deg : m'.degree = n := by
      have := congrArg Finsupp.degree hm_eq
      rw [map_add, Finsupp.degree_single, hm] at this; omega
    obtain ⟨hpos, hneg⟩ := ih m' hm'_deg fun u hu => hbox u (Finsupp.support_mono tsub_le_self hu)
    have hmon : monomial m (1 : R) = X v * monomial m' 1 := by
      rw [← hm_eq, X, monomial_mul_monomial, one_mul]
    have hXdeg : (X v : MvPolynomial σ R).totalDegree + n ≤ n + 1 :=
      (Nat.add_le_add_right (totalDegree_X_le v) n).trans_eq (Nat.add_comm 1 n)
    rw [hmon]
    refine ⟨cone_mono le_rfl le_rfl hXdeg (mul_mem_cone_of_mem_I (hbox v hv).1 hpos), ?_⟩
    rw [show (1 : MvPolynomial σ R) - X v * monomial m' 1 =
        (1 - X v) + X v * (1 - monomial m' 1) by ring]
    exact add_mem_cone (mem_cone_of_mem_I (hbox v hv).2 (by total_degree))
      (cone_mono le_rfl le_rfl hXdeg (mul_mem_cone_of_mem_I (hbox v hv).1 hneg))

/-- If every variable appearing in `p` satisfies the `0/1` box inequalities `X v ∈ I` and
`1 - X v ∈ I`, then `p` is bounded above in `cone I E p.totalDegree` by some nonnegative
constant `C M`. -/
theorem exists_nonneg_const_sub_mem_cone_of_box [IsOrderedRing R] {p : MvPolynomial σ R}
    (hbox : ∀ m ∈ p.support, ∀ v ∈ m.support, X v ∈ I ∧ 1 - X v ∈ I) :
    ∃ M : R, 0 ≤ M ∧ C M - p ∈ cone I E p.totalDegree := by
  refine exists_nonneg_const_sub_mem_cone_of_monomial_two_sided fun m hm => ?_
  obtain ⟨hpos, hneg⟩ := box_monomial_mem_cone (E := E) (hbox m hm)
  have hdeg : m.degree ≤ p.totalDegree := le_totalDegree hm
  exact ⟨1,
    by simpa only [map_one] using add_mem_cone one_mem_cone (cone_mono le_rfl le_rfl hdeg hpos),
    by simpa only [map_one] using cone_mono le_rfl le_rfl hdeg hneg⟩

end Cone

/-- A **pseudo-expectation of degree `d`** for the constraints `f ≥ 0`, `f ∈ I`, and `g = 0`,
`g ∈ E`: a linear map `Ẽ` from polynomials to `R` with `Ẽ 1 = 1`, `Ẽ (s ^ 2 ∏_{f ∈ S} f) ≥ 0`
for finite `S ⊆ I` with `2 deg s + ∑_{f ∈ S} deg f ≤ d`, and `Ẽ (q g) = 0` for `g ∈ E` whenever
`deg (q g) ≤ d`. -/
structure PseudoExpectation (I E : Set (MvPolynomial σ R)) (d : ℕ) where
  /-- The pseudo-expectation, as a linear map. -/
  toLinearMap : MvPolynomial σ R →ₗ[R] R
  /-- `Ẽ 1 = 1`. -/
  map_one : toLinearMap 1 = 1
  /-- `Ẽ (s ^ 2 ∏_{f ∈ S} f) ≥ 0` for `S ⊆ I` when the formal degree is at most `d`. -/
  map_sq_mul_prod_nonneg : ∀ (S : Finset (MvPolynomial σ R)) (s : MvPolynomial σ R), ↑S ⊆ I →
    2 * s.totalDegree + ∑ f ∈ S, f.totalDegree ≤ d → 0 ≤ toLinearMap (s ^ 2 * ∏ f ∈ S, f)
  /-- `Ẽ (q g) = 0` for `g ∈ E` when `q g` has total degree at most `d`. -/
  map_mul_eq_zero : ∀ g ∈ E, ∀ q : MvPolynomial σ R, (q * g).totalDegree ≤ d →
    toLinearMap (q * g) = 0

namespace PseudoExpectation

variable {I E : Set (MvPolynomial σ R)} {d : ℕ}

/-- Evaluation at a point that satisfies the inequalities, and at which the multiples of the
equations of total degree at most `d` vanish, is a pseudo-expectation of degree `d`. -/
noncomputable def ofEval [IsOrderedRing R] (x : σ → R) (hI : ∀ f ∈ I, 0 ≤ eval x f)
    (hE : ∀ g ∈ E, ∀ q : MvPolynomial σ R, (q * g).totalDegree ≤ d → eval x (q * g) = 0) :
    PseudoExpectation I E d where
  toLinearMap := (aeval x).toLinearMap
  map_one := by simp
  map_sq_mul_prod_nonneg S s hS _ := by
    simp only [AlgHom.toLinearMap_apply, map_mul, map_pow, map_prod]
    exact mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun f hf => hI f (hS hf))
  map_mul_eq_zero g hg q hq := hE g hg q hq

/-- The pseudo-expectation `ofEval x hI hE` is evaluation at `x`. -/
@[simp] theorem ofEval_apply [IsOrderedRing R] (x : σ → R) (hI : ∀ f ∈ I, 0 ≤ eval x f)
    (hE : ∀ g ∈ E, ∀ q : MvPolynomial σ R, (q * g).totalDegree ≤ d → eval x (q * g) = 0)
    (p : MvPolynomial σ R) : (ofEval x hI hE).toLinearMap p = eval x p := by
  simp [ofEval]

/-- Every degree-`d` pseudo-expectation is nonnegative on `cone I E d`. -/
theorem nonneg_of_mem_cone [IsOrderedRing R] (P : PseudoExpectation I E d)
    {p : MvPolynomial σ R} (hp : p ∈ cone I E d) : 0 ≤ P.toLinearMap p := by
  obtain ⟨eqs, sums, rfl, heM, heD, hsF, hsW, hsD⟩ := hp
  rw [map_add, map_list_sum, map_list_sum, List.map_map, List.map_map]
  have heq0 : (eqs.map (P.toLinearMap ∘ fun q => q.1 * q.2)).sum = 0 :=
    List.sum_eq_zero (List.forall_mem_map.2 fun q hq =>
      P.map_mul_eq_zero q.2 (heM q hq) q.1 (heD q hq))
  have hsum0 : 0 ≤ (sums.map (P.toLinearMap ∘ Summand.toPoly)).sum :=
    List.sum_nonneg (List.forall_mem_map.2 fun t ht => by
      dsimp only [Function.comp_def]
      rw [Summand.toPoly_def, mul_assoc, C_mul', map_smul, smul_eq_mul]
      exact mul_nonneg (hsW t ht)
        (P.map_sq_mul_prod_nonneg t.factors t.base (hsF t ht)
          (by simpa [Summand.degree_def] using hsD t ht)))
  rw [heq0, zero_add]
  exact hsum0

/-- **Pseudo-expectations rule out refutations**: over a strictly ordered ring, if a
pseudo-expectation of degree `d` exists, there is no Positivstellensatz refutation of degree at
most `d`. -/
theorem not_refutableInDegree [IsStrictOrderedRing R] (P : PseudoExpectation I E d) :
    ¬ RefutableInDegree I E d := fun h => by
  have h0 := P.nonneg_of_mem_cone (neg_one_mem_cone_iff.2 h)
  rw [map_neg, P.map_one] at h0
  linarith [zero_lt_one (α := R)]

end PseudoExpectation

/-- **Soundness of Positivstellensatz refutations**: over a strictly ordered ring, refutable
constraints have no common solution. -/
theorem RefutableInDegree.not_exists_eval [IsStrictOrderedRing R] {I E : Set (MvPolynomial σ R)}
    {d : ℕ} (h : RefutableInDegree I E d) :
    ¬ ∃ x : σ → R, (∀ f ∈ I, 0 ≤ eval x f) ∧ ∀ g ∈ E, eval x g = 0 := by
  rintro ⟨x, hI, hE⟩
  exact (PseudoExpectation.ofEval (d := d) x hI fun g hg q _ => by
    rw [map_mul, hE g hg, mul_zero]).not_refutableInDegree h

/-! ### Equations only -/

/-- A **sum-of-squares refutation of equations is a Positivstellensatz refutation** without
inequality factors, for any set `I` of inequality constraints. -/
theorem _root_.Cslib.Logic.PL.SOS.RefutableInDegree.psatz {F : List (MvPolynomial σ R)} {d : ℕ}
    (I : Set (MvPolynomial σ R)) (h : SOS.RefutableInDegree F d) :
    RefutableInDegree I {g | g ∈ F} d := by
  obtain ⟨r⟩ := SOS.refutableInDegree_iff.1 h
  refine ⟨⟨(List.finRange F.length).map fun i => (r.mult i, F.get i),
    r.squares.map fun p => ⟨∅, p.1, p.2⟩, ?_, by simp,
    List.forall_mem_map.2 fun i _ => r.totalDegree_mul_le i,
    List.forall_mem_map.2 fun _ _ => by simp,
    List.forall_mem_map.2 fun p hp => r.weight_nonneg p hp,
    List.forall_mem_map.2 fun p hp => by
      simpa [Summand.degree] using r.two_mul_totalDegree_le p hp⟩⟩
  rw [List.map_map, List.map_map, ← r.eq, Fin.sum_univ_def]
  simp [Function.comp_def, Summand.toPoly]

/-- Without inequality constraints, Positivstellensatz refutations of the equations `F` are
sum-of-squares refutations. -/
theorem refutableInDegree_empty_iff {F : List (MvPolynomial σ R)} {d : ℕ} :
    RefutableInDegree ∅ {g | g ∈ F} d ↔ SOS.RefutableInDegree F d := by
  refine ⟨fun ⟨r⟩ => ?_, SOS.RefutableInDegree.psatz ∅⟩
  have hfac (t) (ht : t ∈ r.summands) : t.factors = ∅ :=
    Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 (r.factors_subset t ht))
  refine SOS.RefutableInDegree.of_list r.eqTerms
    (fun p hp => ⟨r.eqTerm_mem p hp, r.totalDegree_eqTerm_le p hp⟩)
    (r.summands.map fun t => (t.weight, t.base))
    (List.forall_mem_map.2 fun t ht => r.weight_nonneg t ht)
    (List.forall_mem_map.2 fun t ht => by simpa [Summand.degree, hfac t ht] using r.degree_le t ht)
    ?_
  rw [← r.eq, List.map_map]
  exact congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun t ht => by
    simp [Summand.toPoly, hfac t ht]))

/-- A pseudo-expectation for the equations `F` is a pseudo-expectation for the same equations and
no inequality constraints. -/
def _root_.Cslib.Logic.PL.SOS.PseudoExpectation.psatz {F : List (MvPolynomial σ R)} {d : ℕ}
    (P : SOS.PseudoExpectation F d) : PseudoExpectation ∅ {g | g ∈ F} d where
  toLinearMap := P.toLinearMap
  map_one := P.map_one
  map_sq_mul_prod_nonneg S s hS hd := by
    obtain rfl := Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hS)
    rw [Finset.prod_empty, mul_one]
    exact P.map_sq_nonneg s (by simpa using hd)
  map_mul_eq_zero g hg q hq := P.map_mul_eq_zero g hg q hq

/-- The underlying linear map of `P.psatz` is `P.toLinearMap`. -/
@[simp] theorem _root_.Cslib.Logic.PL.SOS.PseudoExpectation.psatz_toLinearMap
    {F : List (MvPolynomial σ R)} {d : ℕ} (P : SOS.PseudoExpectation F d) :
    P.psatz.toLinearMap = P.toLinearMap := by
  rfl

/-- A degree-`d` Positivstellensatz pseudo-expectation for equations `F` and empty inequalities
yields an equation-system `SOS.PseudoExpectation F d`. -/
def PseudoExpectation.sos {F : List (MvPolynomial σ R)} {d : ℕ}
    (P : PseudoExpectation ∅ {g | g ∈ F} d) : SOS.PseudoExpectation F d where
  toLinearMap := P.toLinearMap
  map_one := P.map_one
  map_sq_nonneg s hs := by
    simpa using P.map_sq_mul_prod_nonneg ∅ s (by simp) (by simpa using hs)
  map_mul_eq_zero f hf q hq := P.map_mul_eq_zero f hf q hq

/-- The underlying linear map of `P.sos` is `P.toLinearMap`. -/
@[simp] theorem PseudoExpectation.sos_toLinearMap {F : List (MvPolynomial σ R)} {d : ℕ}
    (P : PseudoExpectation ∅ {g | g ∈ F} d) :
    P.sos.toLinearMap = P.toLinearMap := by
  rfl

/-! ### Boolean axioms and `0/1` box inequalities -/

/-- The **Boolean axioms** `Xᵥ ² - Xᵥ = 0`. -/
noncomputable def booleanAxioms (V R : Type*) [CommRing R] : Set (MvPolynomial V R) :=
  Set.range fun v => X v ^ 2 - X v

/-- The `0/1` **box inequalities** `Xᵥ ≥ 0` and `1 - Xᵥ ≥ 0`. -/
noncomputable def boxIneqs (V R : Type*) [CommRing R] : Set (MvPolynomial V R) :=
  Set.range X ∪ Set.range fun v => 1 - X v

theorem mem_booleanAxioms {V R : Type*} [CommRing R] {g : MvPolynomial V R} :
    g ∈ booleanAxioms V R ↔ ∃ v, X v ^ 2 - X v = g :=
  Iff.rfl

theorem X_sq_sub_X_mem_booleanAxioms {V R : Type*} [CommRing R] (v : V) :
    (X v ^ 2 - X v : MvPolynomial V R) ∈ booleanAxioms V R :=
  ⟨v, rfl⟩

/-- Every Boolean axiom `X v ^ 2 - X v` has total degree at most `2`. -/
theorem totalDegree_X_sq_sub_X_le {V R : Type*} [CommRing R] (v : V) :
    (X v ^ 2 - X v : MvPolynomial V R).totalDegree ≤ 2 := by
  total_degree

theorem mem_boxIneqs {V R : Type*} [CommRing R] {f : MvPolynomial V R} :
    f ∈ boxIneqs V R ↔ (∃ v, X v = f) ∨ ∃ v, 1 - X v = f :=
  Iff.rfl

theorem X_mem_boxIneqs {V R : Type*} [CommRing R] (v : V) :
    (X v : MvPolynomial V R) ∈ boxIneqs V R :=
  Or.inl ⟨v, rfl⟩

theorem one_sub_X_mem_boxIneqs {V R : Type*} [CommRing R] (v : V) :
    (1 - X v : MvPolynomial V R) ∈ boxIneqs V R :=
  Or.inr ⟨v, rfl⟩

/-- In degree at most `1` the Boolean axioms impose nothing: every multiple of `Xᵥ ² - Xᵥ` of
total degree at most `1` is zero over a domain. -/
theorem eq_zero_of_totalDegree_mul_le_one {V R : Type*} [CommRing R] [IsDomain R]
    {g q : MvPolynomial V R} (hg : g ∈ booleanAxioms V R) (hq : (q * g).totalDegree ≤ 1) :
    q * g = 0 := by
  obtain ⟨v, rfl⟩ := hg
  by_contra hne
  have hdeg : (X v ^ 2 - X v : MvPolynomial V R).totalDegree = 2 := by
    rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt] <;>
      simp [totalDegree_X_pow, totalDegree_neg, totalDegree_X]
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), hdeg] at hq
  omega

end Cslib.Logic.PL.SOS.Psatz
