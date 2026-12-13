/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Correlation.Rectangle
public import CslibFrontier.Computability.Circuit.Frontier.Nondeterministic
import CslibFrontier.Computability.Circuit.Frontier.Correlation.RealRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EntrywisePolynomial
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.WeightedMarginal
import CslibFrontier.Tactic.NatDegree
import Mathlib.Tactic.NormNum

/-!
# Quadratic correlation from distinct cut multiplicities and witness sums

Across a cut with `w` crossing wires, count how many **different assignments to the cut**
extend to a satisfying assignment on each input. Witnesses inducing the same cut assignment
count only once. Suppose the positive counts take at most `d` distinct values for each
fixed assignment to the inputs read on the left. The values can vary across rows.
For a quadratic form with polar rank `ρ` across the input partition, the squared correlation
with nondeterministic acceptance is at most
`(2^w + d).choose d / 2^ρ`.

Splicing gives a factorization of the count matrix through all cut assignments. Interpolating
the acceptance sign separately on each row costs degree `d`. Each coefficient scales the rows
of just one Hadamard power, so the rank bound is independent of the number of different
polynomials. For example, on integers `x,y,h` in a common finite interval starting at zero,
the number of witnesses `h < x` with `h ≠ y` takes only the values `x` and `x - 1` for fixed
`x`, even as the total number of attained counts grows. Applying the real-rank bound to
the resulting matrix gives an average-case obstruction even with many accepting witnesses.

One can also keep every witness, even if several induce the same crossing assignment.
Before projection each full input has a unique trace, so the full-input count matrix
is the acceptance matrix. Summing out the hidden inputs with a product of real weights
preserves the rank upper bound. Interpolate on the distinct nonzero sums to recognize
nonvanishing. Each nonzero sum may belong either to the row's list or to the column's
list. Multiply the two polynomials that vanish on these lists to detect zero. At degrees
`s,t` this costs one Hadamard power of degree `s + t` because the coefficients separate.
For example, a selector choosing between the tests `h < x` and `h < y` gives counts
covered by the singletons `{x}` and `{y}`, even with long rows and columns of distinct counts.
With unit weights this test recognizes existential acceptance.

Before interpolation one may multiply each witness sum by an entry of a scale matrix
`G`. If positive counts factor as `x(i) * y(j)`, scaling by the product of their inverses
makes every positive count one. We bound the two Hadamard powers separately. For example,
at degree two and both ranks equal to two, the cost drops from ten to nine.

In the approximate version for witnesses, a zero scale may discard any input at the
cost of an error only on acceptance. The rank term uses the exact second moment of the
approximating sign. The feasible-state version uses the first two moments of the product
tail via the real-rank/Frobenius bound (`Correlation.RealRank`).

## Main definitions

* `Cslib.Circuits.Frontier.spectrumRankBound` counts pairs of homogeneous monomials.
* `Cslib.Circuits.Frontier.Network.feasibleCutStates`: crossing-wire assignments extending to a
  satisfying assignment on a given input.
* `Cslib.Circuits.Frontier.weightedWitnessCount` sums products of bit weights over witnesses.

## Main results

* `Cslib.Circuits.Frontier.Network.abs_correlation_quadForm_le_of_countSpectrumSecondMoment`:
  arbitrary-spectrum second-moment bound with an explicit product tail.
* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_hiddenCountSpectrumSecondMoment`:
  direct multi-output circuit specialization after hiding witness inputs.
* `Cslib.Circuits.Frontier.Network.sq_correlation_quadForm_mul_le_of_cutMultiplicity`: squared
  correlation bound for Boolean constraint networks by distinct positive cut multiplicities.
* `Cslib.Circuits.Frontier.sq_correlation_quadForm_mul_le_of_hiddenCutMultiplicity`: specialization
  to a multi-output circuit with existentially quantified witness inputs.
* `Cslib.Circuits.Frontier.rank_weightedWitnessCount_le` bounds the rank by two to the
  number of crossing wires, independently of the number of hidden variables.
* `Cslib.Circuits.Frontier.sq_correlation_quadForm_mul_le_of_weightedWitnesses` charges
  row and column lists covering scaled nonzero sums for nonvanishing acceptance.
* `Cslib.Circuits.Frontier.sq_correlation_quadForm_mul_le_of_witnessCounts` charges
  row and column lists covering scaled positive counts for existential acceptance.
* `Cslib.Circuits.Frontier.abs_correlation_quadForm_le_of_witnessResidual` bounds ordinary
  existential acceptance even with cancellation and interpolation errors.

The circuit criteria combine the polynomial method with the frontier compiler. The approximation
and arbitrary-spectrum criteria are original to this library.
-/

public section

namespace Cslib.Circuits.Frontier

open Set Matrix

namespace Network

variable {ι V E : Type*}

/-- Assignments to the crossing edges that extend to a satisfying edge assignment on `x`. -/
@[expose] def feasibleCutStates {U : Type*} (N : Network U ι V E) (L : Set V) (x : ι → U) :
    Set (N.edgeCut L → U) :=
  {s | ∃ α, N.Satisfies x α ∧ (N.edgeCut L).domRestrict α = s}

/-- An input is accepted if and only if some crossing-edge assignment is feasible on it. -/
theorem nonempty_feasibleCutStates_iff {U : Type*} (N : Network U ι V E) (L : Set V)
    (x : ι → U) : (N.feasibleCutStates L x).Nonempty ↔ x ∈ N.accepted :=
  ⟨fun ⟨_, α, hα, _⟩ => ⟨α, hα⟩, fun ⟨α, hα⟩ => ⟨_, α, hα, rfl⟩⟩

/-- Each possible cut assignment is feasible on a rectangle, even in an ambiguous network. -/
theorem mem_feasibleCutStates_iff {U : Type*} (N : Network U ι V E) (L : Set V)
    (s : N.edgeCut L → U) (z : ι → U) :
    s ∈ N.feasibleCutStates L z ↔
      (∃ x, (N.readIn L).domRestrict x = (N.readIn L).domRestrict z ∧
        s ∈ N.feasibleCutStates L x) ∧
      (∃ y, (N.readIn L)ᶜ.domRestrict y = (N.readIn L)ᶜ.domRestrict z ∧
        s ∈ N.feasibleCutStates L y) := by
  refine ⟨fun h => ⟨⟨z, rfl, h⟩, ⟨z, rfl, h⟩⟩, ?_⟩
  rintro ⟨⟨x, hx, α, hα, ha⟩, y, hy, β, hβ, hb⟩
  obtain ⟨γ, hγ, hγα, -⟩ := hα.splice hβ
    (domRestrict_eq_domRestrict_iff.mp (ha.trans hb.symm))
    (domRestrict_eq_domRestrict_iff.mp hx.symm) (domRestrict_eq_domRestrict_iff.mp hy.symm)
  exact ⟨γ, hγ, (domRestrict_eq_domRestrict_iff.mpr
    (hγα.mono (N.edgeCut_subset_touching L))).trans ha⟩

variable (N : Network Bool ι V E) (L : Set V)

variable [Finite E]

open Classical in
/-- The cut multiplicity factors through one index per assignment of the crossing wires. -/
private theorem rank_cutMultiplicity [Finite ι] :
    let X := N.readIn L
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      ((N.feasibleCutStates L (e.symm (p, q))).ncard : ℝ)).rank ≤ 2 ^ (N.edgeCut L).ncard := by
  let X := N.readIn L
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  let := Fintype.ofFinite ↥(N.edgeCut L)
  let A : Matrix (X → Bool) (N.edgeCut L → Bool) ℝ := Matrix.of fun p s =>
    if ∃ x, X.domRestrict x = p ∧ s ∈ N.feasibleCutStates L x then 1 else 0
  let B : Matrix (N.edgeCut L → Bool) (↥Xᶜ → Bool) ℝ := Matrix.of fun s q =>
    if ∃ y, Xᶜ.domRestrict y = q ∧ s ∈ N.feasibleCutStates L y then 1 else 0
  have h : (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      ((N.feasibleCutStates L (e.symm (p, q))).ncard : ℝ)) = A * B := by
    ext p q
    let z := e.symm (p, q)
    have hp : (N.readIn L).domRestrict z = p := congrArg Prod.fst (e.apply_symm_apply (p, q))
    have hq : (N.readIn L)ᶜ.domRestrict z = q := congrArg Prod.snd (e.apply_symm_apply (p, q))
    have hc : (N.feasibleCutStates L z).toFinset =
        Finset.univ.filter fun s => s ∈ N.feasibleCutStates L z := by ext s; simp
    change ((N.feasibleCutStates L z).ncard : ℝ) = _
    rw [ncard_eq_toFinset_card', hc, ← Finset.sum_boole, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs := N.mem_feasibleCutStates_iff L s z
    rw [hp, hq] at hs
    simp only [A, B, X, Matrix.of_apply, hs, ite_mul, one_mul, zero_mul, ite_and]
  dsimp only
  rw [h]
  refine (rank_mul_le_left A B).trans ((rank_le_card_width A).trans ?_)
  simp only [Fintype.card_fun, Fintype.card_bool, Set.fintypeCard_eq_ncard, le_refl]

end Network

private noncomputable def spectrumProduct (D : Finset ℝ) : Polynomial ℝ :=
  ∏ k ∈ D, (1 - Polynomial.C k⁻¹ * Polynomial.X)

private theorem spectrumProduct_natDegree_le (D : Finset ℝ) :
    (spectrumProduct D).natDegree ≤ D.card := by
  unfold spectrumProduct
  nat_degree

private theorem spectrumProduct_eval_of_mem {D : Finset ℝ} {z : ℝ} (hz : z ∈ D) (hn : z ≠ 0) :
    (spectrumProduct D).eval z = 0 := by
  rw [spectrumProduct, Polynomial.eval_prod]
  exact Finset.prod_eq_zero hz (by simp [inv_mul_cancel₀ hn])

private theorem spectrumProduct_coeff_zero (D : Finset ℝ) : (spectrumProduct D).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [spectrumProduct, Polynomial.eval_prod]

private noncomputable def countSpectrumPolynomial (D : Finset ℝ) : Polynomial ℝ :=
  1 - Polynomial.C 2 * spectrumProduct D

private theorem countSpectrumPolynomial_natDegree_le (D : Finset ℝ) :
    (countSpectrumPolynomial D).natDegree ≤ D.card := by
  unfold countSpectrumPolynomial spectrumProduct
  nat_degree

private theorem countSpectrumPolynomial_eval_zero (D : Finset ℝ) :
    (countSpectrumPolynomial D).eval 0 = -1 := by
  norm_num [countSpectrumPolynomial, spectrumProduct, Polynomial.eval_prod]

private theorem abs_countSpectrumPolynomial_error (D : Finset ℝ) (t : ℝ) :
    |(if t = 0 then (-1 : ℝ) else 1) - (countSpectrumPolynomial D).eval t| =
      if t = 0 then 0 else 2 * |∏ k ∈ D, (1 - k⁻¹ * t)| := by
  by_cases ht : t = 0
  · subst t
    simp [countSpectrumPolynomial_eval_zero]
  · simp [countSpectrumPolynomial, spectrumProduct, Polynomial.eval_prod, ht, abs_mul]

/-- Rank budget for two lists of degrees `a,b` after scaling a rank-`r` matrix entrywise
by a rank-`h` matrix. Each degree pair uses the same total degree in both factors. -/
@[expose] def spectrumRankBound (r h a b : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (a + 1), ∑ t ∈ Finset.range (b + 1),
    r.multichoose (s + t) * h.multichoose (s + t)

/-- A rank-one scale and an empty column list recover the ordinary monomial count. -/
theorem spectrumRankBound_one_zero (r a : ℕ) :
    spectrumRankBound r 1 a 0 = (r + a).choose a := by
  unfold spectrumRankBound
  simp only [Nat.multichoose_one, mul_one, Nat.zero_add, Finset.sum_range_one, Nat.add_zero]
  rw [Nat.sum_range_multichoose, Nat.add_comm a r]
  exact Nat.choose_symm_of_eq_add rfl

private theorem rank_spectrumSign_le {α β : Type*} [Finite β]
    (M G : Matrix α β ℝ) {r h a b : ℕ} (hr : M.rank ≤ r) (hg : G.rank ≤ h)
    (D : α → Finset ℝ) (E : β → Finset ℝ)
    (hd : ∀ i, (D i).card ≤ a) (he : ∀ j, (E j).card ≤ b) :
    (Matrix.of fun i j =>
      2 * ((spectrumProduct (D i)).eval (M i j * G i j) *
        (spectrumProduct (E j)).eval (M i j * G i j)) - 1).rank ≤
      spectrumRankBound r h a b := by
  refine (M.rank_row_col_sign_le G (fun i => spectrumProduct (D i)) (fun j => spectrumProduct (E j))
    (fun i => (spectrumProduct_natDegree_le _).trans (hd i))
    (fun j => (spectrumProduct_natDegree_le _).trans (he j))
    (.inl ⟨1, fun _ => spectrumProduct_coeff_zero _⟩)).trans ?_
  unfold spectrumRankBound
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
  simp only [Nat.multichoose_eq]
  exact Nat.mul_le_mul
    (Nat.choose_le_choose _ (Nat.sub_le_sub_right (Nat.add_le_add_right hr _) _))
    (Nat.choose_le_choose _ (Nat.sub_le_sub_right (Nat.add_le_add_right hg _) _))

open Classical in
private theorem sq_correlation_of_values {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) (f : (ι → Bool) → ℝ)
    (T : Set (ι → Bool)) (ha : ∀ x, x ∈ T ↔ f x ≠ 0)
    (G : Matrix (X → Bool) (↥Xᶜ → Bool) ℝ) {h : ℕ} (hg : G.rank ≤ h)
    {a b : ℕ} (D : (X → Bool) → Finset ℝ) (E : (↥Xᶜ → Bool) → Finset ℝ)
    (hd : ∀ i, (D i).card ≤ a) (he : ∀ j, (E j).card ≤ b)
    (hcover : ∀ x, f x ≠ 0 →
      let z := f x * G (X.domRestrict x) (Xᶜ.domRestrict x)
      z ≠ 0 ∧ (z ∈ D (X.domRestrict x) ∨ z ∈ E (Xᶜ.domRestrict x)))
    {r : ℕ}
    (hr : let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
          (Matrix.of fun (u : X → Bool) (v : ↥Xᶜ → Bool) => f (e.symm (u, v))).rank ≤ r) :
    correlation {x | BitString.quadForm Q x} T ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤
      spectrumRankBound r h a b := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  let M := Matrix.of fun (i : X → Bool) (j : ↥Xᶜ → Bool) => f (e.symm (i, j))
  have hmat : Communication.signMatrix ℝ (cutFun T X) =
      Matrix.of fun i j =>
        2 * ((spectrumProduct (D i)).eval (M i j * G i j) *
          (spectrumProduct (E j)).eval (M i j * G i j)) - 1 := by
    ext i j
    let x := e.symm (i, j)
    simp only [Communication.signMatrix_apply, cutFun_eq_true_iff, Matrix.of_apply]
    change (if x ∈ T then (-1 : ℝ) else 1) =
      2 * ((spectrumProduct (D i)).eval (f x * G i j) *
        (spectrumProduct (E j)).eval (f x * G i j)) - 1
    by_cases hz : f x = 0
    · rw [ite_eq_right (mt (ha x).mp (not_not.mpr hz))]
      norm_num [hz, spectrumProduct, Polynomial.eval_prod]
    rw [ite_eq_left ((ha x).mpr hz)]
    have hi : X.domRestrict x = i := congrArg Prod.fst (e.apply_symm_apply (i, j))
    have hj : Xᶜ.domRestrict x = j := congrArg Prod.snd (e.apply_symm_apply (i, j))
    have hx := hcover x hz
    rw [hi, hj] at hx
    rcases hx with ⟨hn, h₁ | h₂⟩
    · rw [spectrumProduct_eval_of_mem h₁ hn, zero_mul, mul_zero, zero_sub]
    · rw [spectrumProduct_eval_of_mem h₂ hn, mul_zero, mul_zero, zero_sub]
  refine (sq_correlation_quadForm_mul_le_rank_signMatrix Q T X).trans ?_
  rw [hmat]
  exact Nat.cast_le.mpr (rank_spectrumSign_le M G hr hg D E hd he)

namespace Network

variable {ι V E : Type*} (N : Network Bool ι V E) (L : Set V) [Finite E]

/-- **Arbitrary-spectrum second-moment cut bound.** Interpolate the acceptance sign on a chosen
finite set `D u` of feasible-state counts for each left input `u`. A zero root contributes
a unit factor. Charge the two moments of the product tail under uniform visible inputs.
The exceptional counts may be arbitrarily large. -/
theorem abs_correlation_quadForm_le_of_countSpectrumSecondMoment [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι (ZMod 2)) {d : ℕ}
    (D : (N.readIn L → Bool) → Finset ℕ) (hd : ∀ u, (D u).card ≤ d) :
    let a := fun x => (N.feasibleCutStates L x).ncard
    let e : (ι → Bool) → ℝ := fun x =>
      if a x = 0 then 0 else
        |∏ k ∈ D ((N.readIn L).domRestrict x), (1 - (k : ℝ)⁻¹ * (a x : ℝ))|
    let E₁ := ∑ x, e x
    let E₂ := ∑ x, (e x) ^ 2
    let K : ℝ := ((2 ^ (N.edgeCut L).ncard + d).choose d : ℕ)
    let C : ℝ := Fintype.card (ι → Bool)
    |correlation {x | BitString.quadForm Q x} N.accepted| * C ≤
      2 * E₁ + √(K * (C + 4 * E₁ + 4 * E₂) * C /
        2 ^ (Q + Qᵀ).cutRank (N.readIn L)) := by
  classical
  intro a e E₁ E₂ K C
  let p := fun u => countSpectrumPolynomial ((D u).image Nat.cast)
  let F : (ι → Bool) → ℝ := fun x => (p ((N.readIn L).domRestrict x)).eval (a x : ℝ)
  let ev := Equiv.piEquivPiSubtypeProd (· ∈ N.readIn L) fun _ => Bool
  let M : Matrix (N.readIn L → Bool) (↥(N.readIn L)ᶜ → Bool) ℝ :=
    Matrix.of fun u v => (a (ev.symm (u, v)) : ℝ)
  have hdeg (u) : (p u).natDegree ≤ d :=
    (countSpectrumPolynomial_natDegree_le _).trans (Finset.card_image_le.trans (hd u))
  have he (u : N.readIn L → Bool) (v : ↥(N.readIn L)ᶜ → Bool) :
      F (ev.symm (u, v)) = (p u).eval (M u v) := by
    have hu : (N.readIn L).domRestrict (ev.symm (u, v)) = u :=
      congrArg Prod.fst (ev.apply_symm_apply (u, v))
    unfold F
    rw [hu]
    rfl
  have hrank : ((Matrix.of fun (u : N.readIn L → Bool) (v : ↥(N.readIn L)ᶜ → Bool) =>
      F (ev.symm (u, v))).rank : ℝ) ≤ K := by
    simp_rw [he]
    exact Nat.cast_le.mpr ((M.rank_row_eval_le_choose p hdeg).trans
      (Nat.choose_le_choose _ (Nat.add_le_add_right (N.rank_cutMultiplicity L) _)))
  have herr (x : ι → Bool) : |(if x ∈ N.accepted then (1 : ℝ) else -1) - F x| = 2 * e x := by
    have hacc : x ∈ N.accepted ↔ a x ≠ 0 := by
      rw [← Nat.pos_iff_ne_zero, Set.ncard_pos, N.nonempty_feasibleCutStates_iff]
    have hsign : (if x ∈ N.accepted then (1 : ℝ) else -1) =
        if (a x : ℝ) = 0 then -1 else 1 := by
      by_cases ha : a x = 0 <;> simp [hacc, ha]
    rw [hsign, show F x = (p ((N.readIn L).domRestrict x)).eval (a x : ℝ) from rfl,
      abs_countSpectrumPolynomial_error]
    simp [e, Finset.prod_image fun _ _ _ _ h => Nat.cast_injective h]
  have H := abs_correlation_quadForm_mul_card_le_of_weightedRankSecondMoment
    Q N.accepted (N.readIn L) F
  dsimp only at H
  simp_rw [herr, mul_pow, ← Finset.mul_sum] at H
  refine H.trans ?_
  have hC : C + 2 * (2 * E₁) + 2 ^ 2 * E₂ = C + 4 * E₁ + 4 * E₂ := by ring
  rw [hC]
  gcongr

/-- **Distinct cut multiplicities.** Suppose every accepted input has a number of feasible
cut assignments in the set `D u` determined by the left input `u`. Squared correlation times `2^ρ`
is at most the number of monomials of degree at most `d` on the space indexed by cut assignments.
There is no bound on the number of ways a fixed cut assignment can be extended. -/
theorem sq_correlation_quadForm_mul_le_of_cutMultiplicity [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) {d : ℕ}
    (D : (N.readIn L → Bool) → Finset ℕ) (hd : ∀ u, (D u).card ≤ d)
    (hD : ∀ x ∈ N.accepted, (N.feasibleCutStates L x).ncard ∈ D ((N.readIn L).domRestrict x)) :
    correlation {x | BitString.quadForm Q x} N.accepted ^ 2 *
        2 ^ (Q + Qᵀ).cutRank (N.readIn L) ≤
      ((2 ^ (N.edgeCut L).ncard + d).choose d : ℕ) := by
  classical
  let a (x : ι → Bool) := ((N.feasibleCutStates L x).ncard : ℝ)
  have ha (x) : x ∈ N.accepted ↔ a x ≠ 0 := by
    unfold a
    rw [Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Set.ncard_pos, N.nonempty_feasibleCutStates_iff]
  rw [← spectrumRankBound_one_zero]
  let G := Matrix.of fun (_ : N.readIn L → Bool) (_ : ↥(N.readIn L)ᶜ → Bool) => (1 : ℝ)
  have hg : G.rank ≤ 1 := by
    simpa only [mul_one] using Matrix.rank_outer_le_one
      (fun _ : N.readIn L → Bool => (1 : ℝ)) (fun _ : ↥(N.readIn L)ᶜ → Bool => (1 : ℝ))
  refine sq_correlation_of_values Q (N.readIn L) a N.accepted ha G hg
    (fun u => (D u).image Nat.cast) (fun _ => ∅)
    (fun u => Finset.card_image_le.trans (hd u)) (fun _ => le_rfl) ?_ (N.rank_cutMultiplicity L)
  intro x hx
  simp only [G, Matrix.of_apply, mul_one]
  exact ⟨hx, Or.inl (Finset.mem_image_of_mem _ (hD x ((ha x).mpr hx)))⟩

end Network

/-- **Nondeterministic circuits.** Hide the witness inputs. At a vertex cut `L`, it suffices
to control the set of possible positive counts of feasible crossing-wire assignments in each row.
The correlation is measured over the visible inputs alone. -/
theorem sq_correlation_quadForm_mul_le_of_hiddenCutMultiplicity
    {σ : Signature} {n k m : ℕ} (c : Circuit σ (n + k) m) (I : Interpretation σ Bool)
    (Acc : Fin m → Set Bool) (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    {d : ℕ}
    (D : ((Compiler.hiddenNetwork c I Acc).readIn L → Bool) → Finset ℕ)
    (hd : ∀ u, (D u).card ≤ d)
    (hD : ∀ x, (∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o) →
      ((Compiler.hiddenNetwork c I Acc).feasibleCutStates L x).ncard ∈
        D (((Compiler.hiddenNetwork c I Acc).readIn L).domRestrict x)) :
    correlation {x | BitString.quadForm Q x}
        {x | ∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o} ^ 2 *
        2 ^ (Q + Qᵀ).cutRank ((Compiler.hiddenNetwork c I Acc).readIn L) ≤
      ((2 ^ ((Compiler.graph c).edgeCut L).ncard + d).choose d : ℕ) := by
  rw [← Compiler.accepted_hiddenNetwork c I Acc]
  refine Network.sq_correlation_quadForm_mul_le_of_cutMultiplicity _ L Q D hd ?_
  rw [Compiler.accepted_hiddenNetwork]
  exact hD

/-- **Circuit-level arbitrary-spectrum tail bound.** Hide the witness inputs of a circuit and
apply the second-moment interpolation bound directly to the feasible crossing-state counts.
The spectrum `D u` for each left input may be nonconsecutive. The explicit product tail
charges all off-spectrum multiplicities. -/
theorem abs_correlation_quadForm_le_of_hiddenCountSpectrumSecondMoment
    {σ : Signature} {n k m : ℕ} (c : Circuit σ (n + k) m) (I : Interpretation σ Bool)
    (Acc : Fin m → Set Bool) (L : Set (Compiler.Vertex c))
    (Q : Matrix (Fin n) (Fin n) (ZMod 2)) {d : ℕ}
    (D : ((Compiler.hiddenNetwork c I Acc).readIn L → Bool) → Finset ℕ)
    (hd : ∀ u, (D u).card ≤ d) :
    let N := Compiler.hiddenNetwork c I Acc
    let a := fun x => (N.feasibleCutStates L x).ncard
    let e : (Fin n → Bool) → ℝ := fun x =>
      if a x = 0 then 0 else
        |∏ j ∈ D ((N.readIn L).domRestrict x), (1 - (j : ℝ)⁻¹ * (a x : ℝ))|
    let E₁ := ∑ x, e x
    let E₂ := ∑ x, (e x) ^ 2
    let K : ℝ := ((2 ^ (N.edgeCut L).ncard + d).choose d : ℕ)
    let C : ℝ := 2 ^ n
    |correlation {x | BitString.quadForm Q x}
      {x | ∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o}| * C ≤
      2 * E₁ + √(K * (C + 4 * E₁ + 4 * E₂) * C /
        2 ^ (Q + Qᵀ).cutRank (N.readIn L)) := by
  dsimp only
  rw [← Compiler.accepted_hiddenNetwork c I Acc]
  have H :=
    (Compiler.hiddenNetwork c I Acc).abs_correlation_quadForm_le_of_countSpectrumSecondMoment
      L Q D hd
  classical
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat] using H

section Witnesses

variable {σ : Signature} {n k m : ℕ} (c : Circuit σ (n + k) m)
    (I : Interpretation σ Bool) (Acc : Fin m → Set Bool)

open Classical in
/-- Sum of the weights of all accepting witnesses, with an independent scalar weight for
each bit value at each position. Unit weights give the usual count. Giving the two values
of one bit opposite signs instead gives the difference of the two counts. -/
@[expose] noncomputable def weightedWitnessCount (w : Fin k → Bool → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ y : Fin k → Bool, if ∀ o, c.eval I (Fin.append x y) o ∈ Acc o then ∏ i, w i (y i) else 0

open Classical in
private theorem weightedWitnessCount_eq (L : Set (Compiler.Vertex c))
    (w : Fin k → Bool → ℝ) (x : Fin n → Bool) :
    let N := (Compiler.network c I Acc).reindex (finSumFinEquiv (m := n) (n := k)).symm
    let F := fun z => ((N.feasibleCutStates L z).ncard : ℝ)
    weightedWitnessCount c I Acc w x = ∑ y, F (Sum.elim x y) * ∏ i, w i (y i) := by
  intro N F
  refine Finset.sum_congr rfl fun y _ => ?_
  have he : Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := by
    rw [← Fin.append_comp_sumElim, Function.comp_assoc]
    exact congrArg (Fin.append x y ∘ ·) finSumFinEquiv.self_comp_symm
  let z := Sum.elim x y
  have hα (α) : N.Satisfies z α ↔
      (∀ o, c.eval I (Fin.append x y) o ∈ Acc o) ∧
      α = fun e => c.program.trace I (Fin.append x y) e.signal.val := by
    unfold N z
    rw [Network.satisfies_reindex_iff, he, Compiler.satisfies_iff]
  split
  next hy =>
    let t := (N.edgeCut L).domRestrict
      (fun e => c.program.trace I (Fin.append x y) e.signal.val)
    have hs : N.feasibleCutStates L z = {t} := by
      ext s
      rw [Set.mem_singleton_iff]
      simp [Network.feasibleCutStates, hα, hy, t, eq_comm]
    unfold F
    rw [hs, ncard_singleton, Nat.cast_one, one_mul]
  next hy =>
    have hs : N.feasibleCutStates L z = ∅ := by
      ext s
      simp [Network.feasibleCutStates, hα, hy]
    unfold F
    rw [hs, ncard_empty, Nat.cast_zero, zero_mul]

open Classical in
private theorem Network.rank_weightedStates {ι κ V E : Type*} [Finite ι] [Fintype κ]
    [DecidableEq κ] [Finite E]
    (N : Network Bool (ι ⊕ κ) V E) (L : Set V) (w : κ → Bool → ℝ) :
    let X := N.hide.readIn L
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    let F := fun z => ((N.feasibleCutStates L z).ncard : ℝ)
    (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      ∑ y, F (Sum.elim (e.symm (p, q)) y) * ∏ i, w i (y i)).rank ≤ 2 ^ (N.edgeCut L).ncard := by
  intro X e F
  exact (Matrix.rank_weightedMarginal_le (N.readIn L) F w).trans (N.rank_cutMultiplicity L)

open Classical in
/-- The rank bound for the full circuit survives summing out *all* witnesses, including
ones that agree on the entire crossing assignment. -/
theorem rank_weightedWitnessCount_le (L : Set (Compiler.Vertex c)) (w : Fin k → Bool → ℝ) :
    let X := (Compiler.hiddenNetwork c I Acc).readIn L
    let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
    (Matrix.of fun (p : X → Bool) (q : ↥Xᶜ → Bool) =>
      weightedWitnessCount c I Acc w (e.symm (p, q))).rank ≤
        2 ^ ((Compiler.graph c).edgeCut L).ncard := by
  let N := (Compiler.network c I Acc).reindex (finSumFinEquiv (m := n) (n := k)).symm
  simp_rw [weightedWitnessCount_eq c I Acc L w]
  exact N.rank_weightedStates L w

/-- **Scaled weighted witnesses.** Multiply the witness sum at a cut entry by the
corresponding entry of `G`. Every nonzero sum must stay nonzero and land on its row or
column list. The list may be chosen using the whole input. Signed weights are allowed. -/
theorem sq_correlation_quadForm_mul_le_of_weightedWitnesses {a b : ℕ}
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (w : Fin k → Bool → ℝ) :
    let X := (Compiler.hiddenNetwork c I Acc).readIn L
    let f := weightedWitnessCount c I Acc w
    let r : ℕ := 2 ^ ((Compiler.graph c).edgeCut L).ncard
    ∀ (G : Matrix (X → Bool) (↥Xᶜ → Bool) ℝ)
      (D : (X → Bool) → Finset ℝ) (E : (↥Xᶜ → Bool) → Finset ℝ),
    (∀ i, (D i).card ≤ a) → (∀ j, (E j).card ≤ b) →
    (∀ x, f x ≠ 0 →
      let z := f x * G (X.domRestrict x) (Xᶜ.domRestrict x)
      z ≠ 0 ∧ (z ∈ D (X.domRestrict x) ∨ z ∈ E (Xᶜ.domRestrict x))) →
    correlation {x | BitString.quadForm Q x} {x | f x ≠ 0} ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤
      spectrumRankBound r G.rank a b := by
  classical
  intro X f r G D E hd he hcover
  exact sq_correlation_of_values Q X f _ (fun _ => Iff.rfl) G le_rfl D E hd he hcover
    (rank_weightedWitnessCount_le c I Acc L w)

/-- **Scaled witness counts.** The scale matrix must preserve nonzero counts and may
be arbitrary on rejections. A single rank-one scale can eliminate both local multiplicities
when the positive counts are a product of two local counts. -/
theorem sq_correlation_quadForm_mul_le_of_witnessCounts {a b : ℕ}
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2)) :
    let X := (Compiler.hiddenNetwork c I Acc).readIn L
    let W := fun x => {y : Fin k → Bool | ∀ o, c.eval I (Fin.append x y) o ∈ Acc o}
    let r : ℕ := 2 ^ ((Compiler.graph c).edgeCut L).ncard
    ∀ (G : Matrix (X → Bool) (↥Xᶜ → Bool) ℝ)
      (D : (X → Bool) → Finset ℝ) (E : (↥Xᶜ → Bool) → Finset ℝ),
    (∀ i, (D i).card ≤ a) → (∀ j, (E j).card ≤ b) →
    (∀ x, (W x).Nonempty →
      let z := ((W x).ncard : ℝ) * G (X.domRestrict x) (Xᶜ.domRestrict x)
      z ≠ 0 ∧ (z ∈ D (X.domRestrict x) ∨ z ∈ E (Xᶜ.domRestrict x))) →
    correlation {x | BitString.quadForm Q x}
        {x | ∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o} ^ 2 *
        2 ^ (Q + Qᵀ).cutRank X ≤ spectrumRankBound r G.rank a b := by
  classical
  intro X W r G D E hd he hcover
  let w := fun (_ : Fin k) (_ : Bool) => (1 : ℝ)
  have hw (x) : weightedWitnessCount c I Acc w x = ((W x).ncard : ℝ) := by
    simp [weightedWitnessCount, W, w, ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hs (x) : weightedWitnessCount c I Acc w x ≠ 0 ↔
      ∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o := by
    rw [hw, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Set.ncard_pos]
    rfl
  have h := sq_correlation_quadForm_mul_le_of_weightedWitnesses c I Acc (a := a) (b := b) L Q w
    G D E hd he (fun x hx => by rw [hw]; exact hcover x ((hs x).mp hx))
  simp_rw [hs] at h
  exact h

open Classical in
/-- **Scaled witness sums with exceptions.** Bound correlation of ordinary existential
acceptance using product weights and an arbitrary entrywise scale `G`. On accepted inputs
charge the absolute product of the two interpolation residuals. Complete cancellation or
a zero scale costs one unit of residual regardless of the number of witnesses. Keep the
exact second moment of the approximating sign in the rank term. -/
theorem abs_correlation_quadForm_le_of_witnessResidual {a b : ℕ}
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (w : Fin k → Bool → ℝ) :
    let X := (Compiler.hiddenNetwork c I Acc).readIn L
    let T := {x | ∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o}
    let r : ℕ := 2 ^ ((Compiler.graph c).edgeCut L).ncard
    ∀ (G : Matrix (X → Bool) (↥Xᶜ → Bool) ℝ)
      (D : (X → Bool) → Finset ℝ) (E : (↥Xᶜ → Bool) → Finset ℝ),
    (∀ i, (D i).card ≤ a) → (∀ j, (E j).card ≤ b) →
    let z := fun x => weightedWitnessCount c I Acc w x * G (X.domRestrict x) (Xᶜ.domRestrict x)
    let R := fun x => (∏ u ∈ D (X.domRestrict x), (1 - u⁻¹ * z x)) *
      ∏ v ∈ E (Xᶜ.domRestrict x), (1 - v⁻¹ * z x)
    let err := ∑ x, if x ∈ T then |R x| else 0
    let mass := ∑ x, (1 - 2 * R x) ^ 2
    let K : ℝ := spectrumRankBound r G.rank a b
    |correlation {x | BitString.quadForm Q x} T| * 2 ^ n ≤
      2 * err + √(K * mass * 2 ^ n / 2 ^ (Q + Qᵀ).cutRank X) := by
  intro X T r G D E hd he z R err mass K
  let F := fun x => 1 - 2 * R x
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  let M := Matrix.of fun (i : X → Bool) (j : ↥Xᶜ → Bool) =>
    weightedWitnessCount c I Acc w (e.symm (i, j))
  have hr : M.rank ≤ r := rank_weightedWitnessCount_le c I Acc L w
  have hrank : ((Matrix.of fun (i : X → Bool) (j : ↥Xᶜ → Bool) =>
      F (e.symm (i, j))).rank : ℝ) ≤ K := by
    have hm : (Matrix.of fun (i : X → Bool) (j : ↥Xᶜ → Bool) => F (e.symm (i, j))) =
        -(Matrix.of fun i j =>
          2 * ((spectrumProduct (D i)).eval (M i j * G i j) *
            (spectrumProduct (E j)).eval (M i j * G i j)) - 1) := by
      ext i j
      have hi : X.domRestrict (e.symm (i, j)) = i := congrArg Prod.fst (e.apply_symm_apply (i, j))
      have hj : Xᶜ.domRestrict (e.symm (i, j)) = j := congrArg Prod.snd (e.apply_symm_apply (i, j))
      simp [F, R, z, hi, hj, M, spectrumProduct, Polynomial.eval_prod]
    rw [hm, Cslib.ForMathlib.Matrix.rank_neg]
    exact Nat.cast_le.mpr (rank_spectrumSign_le M G hr le_rfl D E hd he)
  have H := abs_correlation_quadForm_mul_card_le_of_weightedRank Q T X F
  dsimp only at H
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at H
  refine H.trans ?_
  refine add_le_add (le_of_eq ?_) ?_
  · unfold err
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ T
    · simp [hx, F, abs_mul]
    have hw : weightedWitnessCount c I Acc w x = 0 := by
      unfold weightedWitnessCount
      exact Finset.sum_eq_zero fun y _ => ite_eq_right fun hy => hx ⟨y, hy⟩
    norm_num [hx, F, R, z, hw]
  change _ ≤ √(K * (∑ x, F x ^ 2) * 2 ^ n / 2 ^ (Q + Qᵀ).cutRank X)
  gcongr

end Witnesses

end Cslib.Circuits.Frontier
