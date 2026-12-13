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

For approximate interpolation, choosing a separate finite spectrum on each row charges only
the first two moments of the explicit off-spectrum product tail via the
real-rank/Frobenius bound (`Correlation.RealRank`).

## Main definitions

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
  row and column lists covering nonzero sums for nonvanishing acceptance.
* `Cslib.Circuits.Frontier.sq_correlation_quadForm_mul_le_of_witnessCounts` charges
  row and column lists covering positive counts for existential acceptance.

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

open Classical in
private theorem sq_correlation_of_values {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) (f : (ι → Bool) → ℝ)
    (T : Set (ι → Bool)) (ha : ∀ x, x ∈ T ↔ f x ≠ 0)
    {a b : ℕ} (D : (X → Bool) → Finset ℝ) (E : (↥Xᶜ → Bool) → Finset ℝ)
    (hd : ∀ i, (D i).card ≤ a) (he : ∀ j, (E j).card ≤ b)
    (hcover : ∀ x, f x ≠ 0 → f x ∈ D (X.domRestrict x) ∨ f x ∈ E (Xᶜ.domRestrict x))
    {r : ℕ}
    (hr : let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
          (Matrix.of fun (u : X → Bool) (v : ↥Xᶜ → Bool) => f (e.symm (u, v))).rank ≤ r) :
    correlation {x | BitString.quadForm Q x} T ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤
      ((∑ s ∈ Finset.range (a + 1), ∑ t ∈ Finset.range (b + 1),
        r.multichoose (s + t) : ℕ) : ℝ) := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ X) fun _ => Bool
  let M := Matrix.of fun (i : X → Bool) (j : ↥Xᶜ → Bool) => f (e.symm (i, j))
  have hrM : M.rank ≤ r := hr
  have hmat : Communication.signMatrix ℝ (cutFun T X) =
      Matrix.of fun i j =>
        2 * ((spectrumProduct (D i)).eval (M i j) * (spectrumProduct (E j)).eval (M i j)) - 1 := by
    ext i j
    let x := e.symm (i, j)
    simp only [Communication.signMatrix_apply, cutFun_eq_true_iff, Matrix.of_apply]
    change (if x ∈ T then (-1 : ℝ) else 1) =
      2 * ((spectrumProduct (D i)).eval (f x) * (spectrumProduct (E j)).eval (f x)) - 1
    by_cases h : f x = 0
    · rw [ite_eq_right (mt (ha x).mp (not_not.mpr h))]
      norm_num [h, spectrumProduct, Polynomial.eval_prod]
    rw [ite_eq_left ((ha x).mpr h)]
    have hi : X.domRestrict x = i := congrArg Prod.fst (e.apply_symm_apply (i, j))
    have hj : Xᶜ.domRestrict x = j := congrArg Prod.snd (e.apply_symm_apply (i, j))
    have hx := hcover x h
    rw [hi, hj] at hx
    rcases hx with h₁ | h₂
    · rw [spectrumProduct_eval_of_mem h₁ h, zero_mul, mul_zero, zero_sub]
    · rw [spectrumProduct_eval_of_mem h₂ h, mul_zero, mul_zero, zero_sub]
  have H := sq_correlation_quadForm_mul_le_rank_signMatrix Q T X
  rw [hmat] at H
  refine H.trans (Nat.cast_le.mpr ?_)
  refine (M.rank_row_col_sign_le (fun i => spectrumProduct (D i)) (fun j => spectrumProduct (E j))
    (fun i => (spectrumProduct_natDegree_le _).trans (hd i))
    (fun j => (spectrumProduct_natDegree_le _).trans (he j))
    (.inl ⟨1, fun _ => spectrumProduct_coeff_zero _⟩)).trans ?_
  refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
  rw [Nat.multichoose_eq, Nat.multichoose_eq]
  exact Nat.choose_le_choose _ (Nat.sub_le_sub_right (Nat.add_le_add_right hrM _) _)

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
  have h := sq_correlation_of_values Q (N.readIn L) a N.accepted ha
    (a := d) (b := 0) (fun u => (D u).image Nat.cast) (fun _ => ∅)
    (fun u => Finset.card_image_le.trans (hd u)) (fun _ => le_rfl)
    (fun x hx => Or.inl (Finset.mem_image_of_mem _ (hD x ((ha x).mpr hx))))
    (N.rank_cutMultiplicity L)
  refine h.trans (Nat.cast_le.mpr ?_)
  let r : ℕ := 2 ^ (N.edgeCut L).ncard
  change (∑ s ∈ Finset.range (d + 1), ∑ t ∈ Finset.range 1, r.multichoose (s + t)) ≤
    (r + d).choose d
  simp only [Finset.sum_range_one, Nat.add_zero]
  rw [Nat.sum_range_multichoose, Nat.add_comm d r]
  exact (Nat.choose_symm_of_eq_add rfl).le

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

/-- **Two-sided weighted witnesses.** Each nonzero sum must lie in the list of its row
or its column. The choice of side may vary with the entire visible input. Signed weights
and cancellations are allowed. -/
theorem sq_correlation_quadForm_mul_le_of_weightedWitnesses {a b : ℕ}
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2))
    (w : Fin k → Bool → ℝ) :
    let X := (Compiler.hiddenNetwork c I Acc).readIn L
    let f := weightedWitnessCount c I Acc w
    let r : ℕ := 2 ^ ((Compiler.graph c).edgeCut L).ncard
    ∀ (D : (X → Bool) → Finset ℝ) (E : (↥Xᶜ → Bool) → Finset ℝ),
    (∀ i, (D i).card ≤ a) → (∀ j, (E j).card ≤ b) →
    (∀ x, f x ≠ 0 → f x ∈ D (X.domRestrict x) ∨ f x ∈ E (Xᶜ.domRestrict x)) →
    correlation {x | BitString.quadForm Q x} {x | f x ≠ 0} ^ 2 * 2 ^ (Q + Qᵀ).cutRank X ≤
      ((∑ s ∈ Finset.range (a + 1), ∑ t ∈ Finset.range (b + 1),
        r.multichoose (s + t) : ℕ) : ℝ) := by
  classical
  intro X f r D E hd he hcover
  exact sq_correlation_of_values Q X f _ (fun _ => Iff.rfl) D E hd he hcover
    (rank_weightedWitnessCount_le c I Acc L w)

/-- **Two-sided witness counts.** Cover each positive witness count by either endpoint's
list. Neither the total number of distinct counts nor their magnitudes are bounded. -/
theorem sq_correlation_quadForm_mul_le_of_witnessCounts {a b : ℕ}
    (L : Set (Compiler.Vertex c)) (Q : Matrix (Fin n) (Fin n) (ZMod 2)) :
    let X := (Compiler.hiddenNetwork c I Acc).readIn L
    let W := fun x => {y : Fin k → Bool | ∀ o, c.eval I (Fin.append x y) o ∈ Acc o}
    let r : ℕ := 2 ^ ((Compiler.graph c).edgeCut L).ncard
    ∀ (D : (X → Bool) → Finset ℕ) (E : (↥Xᶜ → Bool) → Finset ℕ),
    (∀ i, (D i).card ≤ a) → (∀ j, (E j).card ≤ b) →
    (∀ x, (W x).Nonempty → (W x).ncard ∈ D (X.domRestrict x) ∨
      (W x).ncard ∈ E (Xᶜ.domRestrict x)) →
    correlation {x | BitString.quadForm Q x}
        {x | ∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o} ^ 2 *
        2 ^ (Q + Qᵀ).cutRank X ≤
      ((∑ s ∈ Finset.range (a + 1), ∑ t ∈ Finset.range (b + 1),
        r.multichoose (s + t) : ℕ) : ℝ) := by
  classical
  intro X W r D E hd he hcover
  let w := fun (_ : Fin k) (_ : Bool) => (1 : ℝ)
  have hw (x) : weightedWitnessCount c I Acc w x = ((W x).ncard : ℝ) := by
    simp [weightedWitnessCount, W, w, ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have hs (x) : weightedWitnessCount c I Acc w x ≠ 0 ↔
      ∃ y : Fin k → Bool, ∀ o, c.eval I (Fin.append x y) o ∈ Acc o := by
    rw [hw, Nat.cast_ne_zero, ← Nat.pos_iff_ne_zero, Set.ncard_pos]
    rfl
  have h := sq_correlation_quadForm_mul_le_of_weightedWitnesses c I Acc (a := a) (b := b) L Q w
    (fun u => (D u).image Nat.cast) (fun v => (E v).image Nat.cast)
    (fun u => Finset.card_image_le.trans (hd u))
    (fun v => Finset.card_image_le.trans (he v))
    (fun x hx => by
      rw [hw]
      exact (hcover x ((hs x).mp hx)).imp (Finset.mem_image_of_mem _)
        (Finset.mem_image_of_mem _))
  simp_rw [hs] at h
  exact h

end Witnesses

end Cslib.Circuits.Frontier
