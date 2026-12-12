/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Andreev
import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick.OneStep
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted-twig formula shrinkage (`Γ = 25/16`) and Andreev's `Ω(N^{41/16} / polylog N)` bound

Paterson and Zwick [Paterson and Zwick, Section 2, Theorem 2.1 and Corollary 2.3][PatersonZwick1993]
introduced the weighted-twig potential `L(F) + α * tw(F)` with single twig weight `α = √3 - 1` to
improve De Morgan formula random-restriction shrinkage from Subbotovskaya's exponent `Γ = 3 / 2`
[Subbotovskaya, pp. 110–112][Subbotovskaya1961]
(`CslibFrontier.Computability.Circuit.Boolean.Formula.Subbotovskaya`) and Impagliazzo and
Nisan's twig-counting bound `Γ ≥ (21 - √73) / 8 ≈ 1.554` (1993) to `Γ ≥ (5 - √3) / 2 ≈ 1.634`
(with multi-weight extensions to larger subtrees in Section 5, yielding
`Ω(N ^ ((7 - √3) / 2 - o(1)))` for Andreev's function [Andreev, pp. 24–29][Andreev1987],
[Jukna, Section 6.5][Jukna2012]), later pushed to the optimal asymptotic exponent `Γ = 2` by
Håstad (1998).

As a purely combinatorial fixed-`k` counterpart to asymptotic independent `p`-restriction
analyses, this module formalizes a
**clean-room rational two-weight twig potential** `μ(F) = 7 * L(F) + 2 * tw(F)` (satisfying
`7 * L(F) ≤ μ(F) ≤ 8 * L(F)`, where `tw(F)` counts twigs—binary gates whose children are both
literals), *after* [Paterson and Zwick, Section 2][PatersonZwick1993], yielding rational
shrinkage exponent `Γ = 25 / 16 = 1.5625` (strictly improving `3 / 2` and `(21 - √73) / 8`) with:
* **Uniform fixed-`k` restrictions** over `PartialAssignment.extensions k` and
  `PartialAssignment.withFree (Fin n) k`, directly strengthening `Subbotovskaya.lean`'s `Γ = 3 / 2`
  in the same combinatorial restriction model;
* **Pure `ℕ` polynomial inequalities with explicit constants** (`175, 63, 126, 200, 400, 29`),
  constant additive offset `63 / 175 < 1`, and zero `o(1)` exponent loss;
* **Uniform block-length coverage** across all `m ≥ Nat.log 2 b + 2`, plus a uniform
  `ω(N ^ (5 / 2))` separation across the entire interval `2 ^ b / b ≤ m ≤ 2 ^ b`.

Using the one-step weighted-twig shrinkage inequality proved in
`CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick.OneStep`
(`8 * muSum1 V E + 25 * μ(E) ≤ 16 * |V| * μ(E) + 63`), we lift `μ` to a semantic measure on Boolean
functions and telescope over `ρ₀.extensions k`: for every `f : BooleanFunction n`, partial
assignment `ρ₀`, and `1 ≤ k ≤ |ρ₀.free|`,
`(175 * S_k - 63 * N_k) ^ 16 * |ρ₀.free| ^ 25 ≤ (200 * L(f↾ρ₀)) ^ 16 * k ^ 25 * N_k ^ 16`
(`Boolean.sum_extensions_formulaSize_sub_pow_sixteen_le`).

Combining this average shrinkage with the canonical Andreev block-survival union bound and
projection lemma (`Boolean.formulaSize_le_of_andreevBlock_nonempty`)
[Andreev, pp. 24–29][Andreev1987], [Jukna, Theorem 6.14][Jukna2012] yields the weighted-twig
Andreev reduction `(175 * L(h) - 126) ^ 16 * m ^ 25 ≤ (400 * L(andreev b m)) ^ 16 * r ^ 25`
(`Boolean.formulaSize_sub_pow_sixteen_mul_pow_twentyFive_le_andreev`) and, via Shannon counting
(`Boolean.exists_hard_function_formulaSize`), the general-`m` (`m ≥ ⌊log₂ b⌋ + 2`) lower bound
(`Boolean.two_pow_mul_pow_twentyFive_le_formulaSize_andreev_pow_sixteen`), its balanced `m = 2 ^ b`
`Ω(N ^ (41 / 16) / polylog N)` specialization
(`Boolean.two_pow_fortyOne_mul_le_formulaSize_andreev_pow_sixteen`), and the `ω(N ^ (5 / 2))`
lower bound breaking the `N ^ (5 / 2)` Subbotovskaya–Andreev ceiling across `2 ^ b / b ≤ m ≤ 2 ^ b`
(`Boolean.exists_const_mul_pow_five_lt_formulaSize_andreev_sq`).

## Main results

* `Cslib.Circuits.Boolean.sum_extensions_formulaSize_sub_pow_sixteen_le`: average weighted-twig
  formula shrinkage with exponent `25 / 16` over all extensions of `ρ₀` leaving `k` inputs free.
* `Cslib.Circuits.Boolean.exists_mem_formulaSize_sub_pow_sixteen_le`: existence of a shrunken
  restriction inside any subset `A ⊆ ρ₀.extensions k` of density at least `1 / 2`.
* `Cslib.Circuits.Boolean.exists_withFree_formulaSize_sub_pow_sixteen_le`: deterministic
  `Γ = 25 / 16` formula shrinkage leaving `k` inputs free.
* `Cslib.Circuits.Boolean.formulaSize_sub_pow_sixteen_mul_pow_twentyFive_le_andreev`:
  `Γ = 25 / 16` reduction from an arbitrary `b`-bit function `h` to `andreev b m`.
* `Cslib.Circuits.Boolean.two_pow_mul_pow_twentyFive_le_formulaSize_andreev_pow_sixteen`:
  general-`m` (`m ≥ ⌊log₂ b⌋ + 2`) De Morgan formula size lower bound
  `Ω(2 ^ b * m ^ (25 / 16) / (b * (log b) ^ (25 / 16)))` for `andreev b m`.
* `Cslib.Circuits.Boolean.two_pow_fortyOne_mul_le_formulaSize_andreev_pow_sixteen`: explicit
  `Ω(N ^ (41 / 16) / polylog N)` specialization at `m = 2 ^ b`.
* `Cslib.Circuits.Boolean.exists_const_mul_pow_five_lt_formulaSize_andreev_sq`: for every
  constant `C`, `andreev b m` exceeds `√C * N ^ (5 / 2)` in formula leaf size for all sufficiently
  large `b` and all block sizes `2 ^ b / b ≤ m ≤ 2 ^ b`.

## Implementation notes

The semantic potential `formulaPotential f` minimizes `muExt E` over all extended NNF formulas
computing `f`. Irrelevant coordinates outside `ρ.free` are pruned via `pruneList` (preserving
cleanliness, semantics, and non-increasing `μ`) before invoking `PatersonZwick.pz_one_step_all`.
The rational exponent `Γ = 25 / 16` is propagated across steps using the exact `ℕ` polynomial
inequality `(y + 25) ^ 9 * y ^ 16 ≤ (y + 9) ^ 25` certified by `decide` on dense coefficient lists.

## References

* [M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under Restriction*
  ][PatersonZwick1993]
* [A. E. Andreev, *On a Method for Obtaining More Than Quadratic Effective Lower Bounds for the
  Complexity of π-Schemes*][Andreev1987]
* [B. A. Subbotovskaya, *Realizations of Linear Functions by Formulas Using `∨`, `&`, `-`*
  ][Subbotovskaya1961]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean

open BitString Finset Function Formula PatersonZwick

variable {n b m : ℕ}

/-! ### Semantic weighted-twig potential and one-step shrinkage -/

/-- Minimum weighted-twig potential `μ(E)` over all extended NNF De Morgan formulas `E` computing
`f`. -/
private noncomputable def formulaPotential (f : BooleanFunction n) : ℕ :=
  sInf {M | ∃ E : ExtFormula n, (∀ x, E.eval x = f x) ∧ muExt E = M}

private theorem formulaPotential_le {f : BooleanFunction n} {E : ExtFormula n}
    (hE : ∀ x, E.eval x = f x) :
    formulaPotential f ≤ muExt E :=
  Nat.sInf_le ⟨E, hE, rfl⟩

private theorem exists_extFormula_muExt_eq (f : BooleanFunction n) :
    ∃ E : ExtFormula n, (∀ x, E.eval x = f x) ∧ muExt E = formulaPotential f := by
  obtain ⟨F, hF⟩ := Formula.exists_computes f
  refine Nat.sInf_mem
    (s := {M | ∃ E : ExtFormula n, (∀ x, E.eval x = f x) ∧ muExt E = M})
    ⟨_, ofFormula F false, fun x => ?_, rfl⟩
  rw [eval_ofFormula, Bool.xor_false, hF x]

private theorem seven_mul_formulaSize_le_formulaPotential (f : BooleanFunction n) :
    7 * formulaSize f ≤ formulaPotential f := by
  obtain ⟨E, hE, hM⟩ := exists_extFormula_muExt_eq f
  have hL : formulaSize f ≤ E.leafCount := by
    have hcomp : (toFormula E).Computes interpretation f :=
      fun x => (eval_toFormula E x).trans (hE x)
    exact (formulaSize_le hcomp).trans_eq (leafSize_toFormula E)
  have hsand := (seven_mul_le_mu_le_eight_mul E).1
  omega

private theorem formulaPotential_le_eight_mul_formulaSize (f : BooleanFunction n) :
    formulaPotential f ≤ 8 * formulaSize f := by
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq f
  have heval : ∀ x, (ofFormula F false).eval x = f x := fun x => by
    rw [eval_ofFormula, Bool.xor_false, hF x]
  have hle : formulaPotential f ≤ muExt (ofFormula F false) := formulaPotential_le heval
  have hsand := (seven_mul_le_mu_le_eight_mul (ofFormula F false)).2
  have hleaf := leafCount_ofFormula_le F false
  omega

/-- Iteratively eliminate a list of irrelevant coordinates by clean restriction to `false`. -/
private def pruneList : List (Fin n) → ExtFormula n → ExtFormula n
  | [], E => E
  | j :: js, E => pruneList js (cleanRestrict1 j false E)

/-- Specification for iterative pruning of irrelevant coordinates via `pruneList`. -/
private structure PruneSpec (g : BooleanFunction n) (L : List (Fin n)) (E E' : ExtFormula n) :
    Prop where
  /-- The pruned formula is clean. -/
  clean : IsCleanExt E'
  /-- The pruned formula still computes `g`. -/
  eval_eq : ∀ x, E'.eval x = g x
  /-- Pruning does not increase the weighted-twig potential `muExt`. -/
  mu_le : muExt E' ≤ muExt E
  /-- Any variable occurring after pruning lies outside `L` and occurred before. -/
  occurs : ∀ u, extOccurs u E' = true → u ∉ L ∧ extOccurs u E = true

private theorem pruneList_spec {g : BooleanFunction n} {S : Finset (Fin n)}
    (hdep : DependsOn g S) :
    ∀ (L : List (Fin n)) (E : ExtFormula n),
      (∀ j ∈ L, j ∉ S) →
      IsCleanExt E →
      (∀ x, E.eval x = g x) →
      PruneSpec g L E (pruneList L E)
  | [], E, _, hclean, heval =>
    ⟨hclean, heval, Nat.le_refl _, fun _ hu => ⟨by simp, hu⟩⟩
  | j :: js, E, hdisj, _, heval => by
    have hj : j ∉ S := hdisj j (List.mem_cons_self ..)
    have hE1_clean : IsCleanExt (cleanRestrict1 j false E) := cleanRestrict1_clean j false E
    have hE1_eval : ∀ x, (cleanRestrict1 j false E).eval x = g x := fun x => by
      rw [cleanRestrict1_eval, heval]
      refine hdep fun i hi => ?_
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      exact update_of_ne hij false x
    have hE1_mu : muExt (cleanRestrict1 j false E) ≤ muExt E := muExt_cleanRestrict1_le j false E
    have ih := pruneList_spec hdep js (cleanRestrict1 j false E)
      (fun u hu => hdisj u (List.mem_cons_of_mem j hu)) hE1_clean hE1_eval
    refine ⟨ih.clean, ih.eval_eq, ih.mu_le.trans hE1_mu, fun u hu => ?_⟩
    obtain ⟨hujs, hu1⟩ := ih.occurs u hu
    obtain ⟨huj, huE⟩ := cleanRestrict1_occurs j false E u hu1
    exact ⟨by simp [huj, hujs], huE⟩

private theorem exists_clean_supported_muExt_eq {g : BooleanFunction n} {S : Finset (Fin n)}
    (hdep : DependsOn g S) :
    ∃ E : ExtFormula n,
      IsCleanExt E ∧ SupportedOn S.toList E ∧ (∀ x, E.eval x = g x) ∧
        muExt E = formulaPotential g := by
  obtain ⟨E₀, hE₀_eval, hE₀_mu⟩ := exists_extFormula_muExt_eq g
  let E₁ := cleanExt E₀
  have hE₁_spec := cleanExt_spec E₀
  have hE₁_mu : muExt E₁ ≤ muExt E₀ := muExt_cleanExt_le E₀
  have hE₁_eval : ∀ x, E₁.eval x = g x := fun x => (hE₁_spec.eval_eq x).trans (hE₀_eval x)
  let E := pruneList Sᶜ.toList E₁
  have hpr := pruneList_spec hdep Sᶜ.toList E₁
    (fun j hj => by simpa only [mem_toList, mem_compl] using hj)
    hE₁_spec.clean hE₁_eval
  refine ⟨E, hpr.clean, fun u hu => ?_, hpr.eval_eq, ?_⟩
  · have hu_not : u ∉ Sᶜ.toList := (hpr.occurs u hu).1
    rw [mem_toList]
    simpa only [mem_toList, mem_compl, not_not] using hu_not
  · exact le_antisymm (hpr.mu_le.trans (hE₁_mu.trans_eq hE₀_mu)) (formulaPotential_le hpr.eval_eq)

/-- Single-step semantic weighted-twig shrinkage over the free coordinates of `ρ`:
`8 * ∑_{i ∈ ρ.free} (μ(f↾ρ_{i=0}) + μ(f↾ρ_{i=1})) + 25 * μ(f↾ρ) ≤ 16 * |ρ.free| * μ(f↾ρ) + 63`. -/
private theorem sum_formulaPotential_restrict_update_le (f : BooleanFunction n)
    (ρ : PartialAssignment (Fin n)) :
    8 * ∑ i ∈ ρ.free,
        (formulaPotential (f ∘ PartialAssignment.fill (update ρ i (some false))) +
          formulaPotential (f ∘ PartialAssignment.fill (update ρ i (some true)))) +
      25 * formulaPotential (f ∘ ρ.fill) ≤
    16 * #ρ.free * formulaPotential (f ∘ ρ.fill) + 63 := by
  set g := f ∘ ρ.fill
  have hdep : DependsOn g ρ.free := PartialAssignment.dependsOn_comp_fill_free f ρ
  obtain ⟨E, hclean, hsupp, heval, hmu⟩ := exists_clean_supported_muExt_eq hdep
  have hone := pz_one_step_all ρ.free.toList (Finset.nodup_toList ρ.free) E hclean hsupp
  rw [Finset.length_toList, hmu] at hone
  have hle_i (i : Fin n) (hi : i ∈ ρ.free) (b : Bool) :
      formulaPotential (f ∘ PartialAssignment.fill (update ρ i (some b))) ≤
        muExt (cleanRestrict1 i b E) := by
    refine formulaPotential_le fun x => ?_
    rw [cleanRestrict1_eval, heval]
    have hfill := PartialAssignment.comp_fill_update_empty_of_mem_free (f := f) hi b
    have hpt := congrFun hfill x
    simpa only [g, comp_apply, PartialAssignment.fill_update_empty] using hpt
  have hsum_le :
      ∑ i ∈ ρ.free,
        (formulaPotential (f ∘ PartialAssignment.fill (update ρ i (some false))) +
          formulaPotential (f ∘ PartialAssignment.fill (update ρ i (some true)))) ≤
        muSum1 ρ.free.toList E := by
    unfold muSum1
    rw [← List.sum_toFinset _ (Finset.nodup_toList ρ.free), Finset.toList_toFinset]
    exact sum_le_sum fun i hi => Nat.add_le_add (hle_i i hi false) (hle_i i hi true)
  omega

/-! ### Elementary polynomial ratio for `Γ = 25 / 16` -/

private def evalPoly (y : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + y * evalPoly y cs

private def polyAdd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private def polyScale (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: p => (k * a) :: polyScale k p

private def polyShift : ℕ → List ℕ → List ℕ
  | 0, p => p
  | k + 1, p => 0 :: polyShift k p

private def polyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

private def polyPow (p : List ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => polyMul p (polyPow p k)

private def polyLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | a :: p, [] => decide (a = 0) && polyLe p []
  | a :: p, b :: q => decide (a ≤ b) && polyLe p q

private theorem evalPoly_polyAdd (y : ℕ) : ∀ p q : List ℕ,
    evalPoly y (polyAdd p q) = evalPoly y p + evalPoly y q
  | [], q => by simp [polyAdd, evalPoly]
  | a :: p, [] => by simp [polyAdd, evalPoly]
  | a :: p, b :: q => by
    simp only [polyAdd, evalPoly, evalPoly_polyAdd y p q, Nat.mul_add]
    omega

private theorem evalPoly_polyScale (y k : ℕ) : ∀ p : List ℕ,
    evalPoly y (polyScale k p) = k * evalPoly y p
  | [] => by simp [polyScale, evalPoly]
  | a :: p => by
    simp only [polyScale, evalPoly, evalPoly_polyScale y k p, Nat.mul_add]
    ring

private theorem evalPoly_polyShift (y : ℕ) : ∀ (k : ℕ) (p : List ℕ),
    evalPoly y (polyShift k p) = y ^ k * evalPoly y p
  | 0, p => by simp [polyShift]
  | k + 1, p => by
    simp only [polyShift, evalPoly, evalPoly_polyShift y k p, Nat.zero_add, pow_succ]
    ring

private theorem evalPoly_polyMul (y : ℕ) : ∀ p q : List ℕ,
    evalPoly y (polyMul p q) = evalPoly y p * evalPoly y q
  | [], _ => by simp [polyMul, evalPoly]
  | a :: p, q => by
    simp only [polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly,
      evalPoly_polyMul y p q, Nat.zero_add]
    ring

private theorem evalPoly_polyPow (y : ℕ) (p : List ℕ) : ∀ k : ℕ,
    evalPoly y (polyPow p k) = evalPoly y p ^ k
  | 0 => by simp [polyPow, evalPoly]
  | k + 1 => by
    simp only [polyPow, evalPoly_polyMul, evalPoly_polyPow y p k, pow_succ']

private theorem evalPoly_le_of_polyLe (y : ℕ) : ∀ p q : List ℕ,
    polyLe p q = true → evalPoly y p ≤ evalPoly y q
  | [], _, _ => by simp [evalPoly]
  | a :: p, [], h => by
    simp only [polyLe, Bool.and_eq_true] at h
    have ha : a = 0 := of_decide_eq_true h.1
    have hp : evalPoly y p = 0 := Nat.le_zero.1 (evalPoly_le_of_polyLe y p [] h.2)
    simp [evalPoly, ha, hp]
  | a :: p, b :: q, h => by
    simp only [polyLe, Bool.and_eq_true] at h
    have hab : a ≤ b := of_decide_eq_true h.1
    have hpq := evalPoly_le_of_polyLe y p q h.2
    have hmul := Nat.mul_le_mul_left y hpq
    simp only [evalPoly]
    omega

private theorem pz_step_poly (y : ℕ) : (y + 25) ^ 9 * y ^ 16 ≤ (y + 9) ^ 25 := by
  have hle : polyLe (polyShift 16 (polyPow [25, 1] 9)) (polyPow [9, 1] 25) = true := by decide
  have hev := evalPoly_le_of_polyLe y _ _ hle
  rw [evalPoly_polyShift, evalPoly_polyPow, evalPoly_polyPow] at hev
  have e25 : evalPoly y [25, 1] = y + 25 := by
    simp only [evalPoly]
    omega
  have e9 : evalPoly y [9, 1] = y + 9 := by
    simp only [evalPoly]
    omega
  rw [e25, e9, mul_comm] at hev
  exact hev

/-- One-step ratio inequality for exponent `25 / 16`:
`(16 * t - 25) ^ 16 * t ^ 25 ≤ (16 * t) ^ 16 * (t - 1) ^ 25` for `t ≥ 2`. -/
private theorem pz_step_ratio {t : ℕ} (ht : 2 ≤ t) :
    (16 * t - 25) ^ 16 * t ^ 25 ≤ (16 * t) ^ 16 * (t - 1) ^ 25 := by
  have hpoly := pz_step_poly (16 * t - 25)
  have hy25 : 16 * t - 25 + 25 = 16 * t := by omega
  have hy9 : 16 * t - 25 + 9 = 16 * (t - 1) := by omega
  rw [hy25, hy9] at hpoly
  have hmul : (16 * t) ^ 16 * ((16 * t) ^ 9 * (16 * t - 25) ^ 16) ≤
      (16 * t) ^ 16 * (16 * (t - 1)) ^ 25 := Nat.mul_le_mul_left _ hpoly
  have hL : (16 * t) ^ 16 * ((16 * t) ^ 9 * (16 * t - 25) ^ 16) =
      16 ^ 25 * ((16 * t - 25) ^ 16 * t ^ 25) := by ring
  have hR : (16 * t) ^ 16 * (16 * (t - 1)) ^ 25 =
      16 ^ 25 * ((16 * t) ^ 16 * (t - 1) ^ 25) := by ring
  rw [hL, hR] at hmul
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-! ### Multi-step average weighted-twig shrinkage (`Γ = 25 / 16`) -/

private theorem sum_extensions_formulaPotential_sub_pow_sixteen_le (f : BooleanFunction n)
    (ρ₀ : PartialAssignment (Fin n)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ #ρ₀.free) :
    (25 * ∑ ρ ∈ ρ₀.extensions k, formulaPotential (f ∘ ρ.fill) - 63 * #(ρ₀.extensions k)) ^ 16 *
        (#ρ₀.free) ^ 25 ≤
      (25 * formulaPotential (f ∘ ρ₀.fill)) ^ 16 * k ^ 25 * #(ρ₀.extensions k) ^ 16 := by
  set s := #ρ₀.free
  set M₀ := formulaPotential (f ∘ ρ₀.fill)
  obtain ⟨d, hd⟩ : ∃ d, k + d = s := ⟨s - k, by omega⟩
  induction d generalizing k with
  | zero =>
    have hks : k = s := by omega
    subst hks
    have hexts : ρ₀.extensions s = {ρ₀} := by
      ext ρ
      simp only [PartialAssignment.mem_extensions, mem_singleton]
      refine ⟨fun ⟨hext, hfree⟩ => ?_, fun h => h.symm ▸ (⟨.refl ρ₀, rfl⟩ : _ ∧ _)⟩
      have hsub : ρ.free = ρ₀.free := eq_of_subset_of_card_le hext.free_subset (by rw [hfree])
      funext i
      by_cases hi : i ∈ ρ₀.free
      · have hi' : i ∈ ρ.free := hsub ▸ hi
        rw [PartialAssignment.mem_free.1 hi, PartialAssignment.mem_free.1 hi']
      · obtain ⟨c, hc⟩ :=
          Option.ne_none_iff_exists'.1 fun h => hi (PartialAssignment.mem_free.2 h)
        rw [hc, hext i c hc]
    rw [hexts, sum_singleton, card_singleton, mul_one, one_pow, mul_one]
    exact Nat.mul_le_mul_right (s ^ 25) (Nat.pow_le_pow_left (Nat.sub_le (25 * M₀) 63) 16)
  | succ d ih =>
    set t := k + 1
    have ht2 : 2 ≤ t := by omega
    have hts : t ≤ s := by omega
    have hih := ih (k := t) (by omega) hts (by omega)
    set S_t := ∑ ρ ∈ ρ₀.extensions t, formulaPotential (f ∘ ρ.fill)
    set N_t := #(ρ₀.extensions t)
    set S_k := ∑ ρ ∈ ρ₀.extensions k, formulaPotential (f ∘ ρ.fill)
    set N_k := #(ρ₀.extensions k)
    have hstep_rec : 8 * ((s - k) * S_k) + 25 * S_t ≤ 16 * t * S_t + 63 * N_t := by
      have hdc : (s - k) * S_k = ∑ ρ ∈ ρ₀.extensions t, ∑ i ∈ ρ.free,
          (formulaPotential (f ∘ PartialAssignment.fill (update ρ i (some false))) +
            formulaPotential (f ∘ PartialAssignment.fill (update ρ i (some true)))) := by
        simpa only [S_k, t, Nat.add_sub_cancel] using
          (PartialAssignment.sum_extensions_update ρ₀ (by omega : 1 ≤ t)
            (fun ρ => formulaPotential (f ∘ ρ.fill))).symm
      rw [hdc, mul_sum, mul_sum, ← sum_add_distrib]
      calc ∑ ρ ∈ ρ₀.extensions t,
            (8 * ∑ i ∈ ρ.free,
                (formulaPotential (f ∘ PartialAssignment.fill (update ρ i (some false))) +
                  formulaPotential (f ∘ PartialAssignment.fill (update ρ i (some true)))) +
              25 * formulaPotential (f ∘ ρ.fill))
          ≤ ∑ ρ ∈ ρ₀.extensions t, (16 * #ρ.free * formulaPotential (f ∘ ρ.fill) + 63) :=
            sum_le_sum fun ρ _ => sum_formulaPotential_restrict_update_le f ρ
        _ = ∑ ρ ∈ ρ₀.extensions t, (16 * t * formulaPotential (f ∘ ρ.fill) + 63) :=
            sum_congr rfl fun ρ hρ => by rw [(PartialAssignment.mem_extensions.1 hρ).2]
        _ = 16 * t * S_t + 63 * N_t := by
            rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_comm N_t 63]
    have hcard_rec : (s - k) * N_k = 2 * t * N_t := by
      simpa only [t, Nat.add_sub_cancel] using
        PartialAssignment.mul_card_extensions_sub_one ρ₀ (by omega : 1 ≤ t)
    have hsub_rec :
        8 * (s - k) * (25 * S_k - 63 * N_k) ≤ (16 * t - 25) * (25 * S_t - 63 * N_t) := by
      rw [Nat.mul_sub_left_distrib (8 * (s - k)), Nat.mul_sub_left_distrib (16 * t - 25)]
      have hA : 8 * (s - k) * (25 * S_k) + 25 * (25 * S_t) ≤
          16 * t * (25 * S_t) + 25 * (63 * N_t) := by
        have h25 := Nat.mul_le_mul_left 25 hstep_rec
        linarith
      have hD : 8 * (s - k) * (63 * N_k) = 16 * t * (63 * N_t) := by
        calc 8 * (s - k) * (63 * N_k)
            = 8 * 63 * ((s - k) * N_k) := by ring
          _ = 8 * 63 * (2 * t * N_t) := by rw [hcard_rec]
          _ = 16 * t * (63 * N_t) := by ring
      have hsub25 : (16 * t - 25) * (25 * S_t) + 25 * (25 * S_t) = 16 * t * (25 * S_t) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hsub63 : (16 * t - 25) * (63 * N_t) + 25 * (63 * N_t) = 16 * t * (63 * N_t) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have hlin : 8 * (s - k) * (25 * S_k) + (16 * t - 25) * (63 * N_t) ≤
          (16 * t - 25) * (25 * S_t) + 8 * (s - k) * (63 * N_k) := by linarith
      omega
    have hpow16 :
        (8 * (s - k) * (25 * S_k - 63 * N_k)) ^ 16 ≤
          ((16 * t - 25) * (25 * S_t - 63 * N_t)) ^ 16 := Nat.pow_le_pow_left hsub_rec 16
    have hratio : (16 * t - 25) ^ 16 * t ^ 25 ≤ (16 * t) ^ 16 * k ^ 25 := by
      simpa only [t, Nat.add_sub_cancel] using pz_step_ratio ht2
    have hcard8 : 8 * (s - k) * N_k = 16 * t * N_t := by
      calc 8 * (s - k) * N_k = 8 * ((s - k) * N_k) := by ring
        _ = 8 * (2 * t * N_t) := by rw [hcard_rec]
        _ = 16 * t * N_t := by ring
    have hsk : 0 < s - k := by omega
    have hpos : 0 < (8 * (s - k)) ^ 16 := by positivity
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc (25 * S_k - 63 * N_k) ^ 16 * s ^ 25 * (8 * (s - k)) ^ 16
        = (8 * (s - k) * (25 * S_k - 63 * N_k)) ^ 16 * s ^ 25 := by ring
      _ ≤ ((16 * t - 25) * (25 * S_t - 63 * N_t)) ^ 16 * s ^ 25 :=
          Nat.mul_le_mul_right _ hpow16
      _ = (16 * t - 25) ^ 16 * ((25 * S_t - 63 * N_t) ^ 16 * s ^ 25) := by ring
      _ ≤ (16 * t - 25) ^ 16 * ((25 * M₀) ^ 16 * t ^ 25 * N_t ^ 16) :=
          Nat.mul_le_mul_left _ hih
      _ = ((16 * t - 25) ^ 16 * t ^ 25) * (25 * M₀) ^ 16 * N_t ^ 16 := by ring
      _ ≤ ((16 * t) ^ 16 * k ^ 25) * (25 * M₀) ^ 16 * N_t ^ 16 := by gcongr
      _ = (25 * M₀) ^ 16 * k ^ 25 * (16 * t * N_t) ^ 16 := by ring
      _ = (25 * M₀) ^ 16 * k ^ 25 * (8 * (s - k) * N_k) ^ 16 := by rw [← hcard8]
      _ = (25 * M₀) ^ 16 * k ^ 25 * N_k ^ 16 * (8 * (s - k)) ^ 16 := by ring

/-- **Weighted-twig average formula shrinkage (`Γ = 25 / 16`)** over all extensions of `ρ₀` with
`k` free inputs (clean-room rational two-weight potential `μ = 7 * L + 2 * tw`, after
[Paterson and Zwick, Section 2][PatersonZwick1993]): for `1 ≤ k ≤ |ρ₀.free|`, letting
`S_k = ∑ ρ ∈ ρ₀.extensions k, L(f↾ρ)` and `N_k = |ρ₀.extensions k|`,
`(175 * S_k - 63 * N_k) ^ 16 * |ρ₀.free| ^ 25 ≤ (200 * L(f↾ρ₀)) ^ 16 * k ^ 25 * N_k ^ 16`. -/
theorem sum_extensions_formulaSize_sub_pow_sixteen_le (f : BooleanFunction n)
    (ρ₀ : PartialAssignment (Fin n)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ #ρ₀.free) :
    (175 * ∑ ρ ∈ ρ₀.extensions k, formulaSize (f ∘ ρ.fill) - 63 * #(ρ₀.extensions k)) ^ 16 *
        (#ρ₀.free) ^ 25 ≤
      (200 * formulaSize (f ∘ ρ₀.fill)) ^ 16 * k ^ 25 * #(ρ₀.extensions k) ^ 16 := by
  have hpot := sum_extensions_formulaPotential_sub_pow_sixteen_le f ρ₀ hk1 hk
  have hsum_le :
      7 * ∑ ρ ∈ ρ₀.extensions k, formulaSize (f ∘ ρ.fill) ≤
        ∑ ρ ∈ ρ₀.extensions k, formulaPotential (f ∘ ρ.fill) := by
    rw [mul_sum]
    exact sum_le_sum fun ρ _ => seven_mul_formulaSize_le_formulaPotential (f ∘ ρ.fill)
  have hsub_le :
      175 * ∑ ρ ∈ ρ₀.extensions k, formulaSize (f ∘ ρ.fill) - 63 * #(ρ₀.extensions k) ≤
        25 * ∑ ρ ∈ ρ₀.extensions k, formulaPotential (f ∘ ρ.fill) - 63 * #(ρ₀.extensions k) :=
    Nat.sub_le_sub_right (by omega) _
  have hM0_le : 25 * formulaPotential (f ∘ ρ₀.fill) ≤ 200 * formulaSize (f ∘ ρ₀.fill) := by
    have := formulaPotential_le_eight_mul_formulaSize (f ∘ ρ₀.fill)
    omega
  calc (175 * ∑ ρ ∈ ρ₀.extensions k, formulaSize (f ∘ ρ.fill) - 63 * #(ρ₀.extensions k)) ^ 16 *
          (#ρ₀.free) ^ 25
      ≤ (25 * ∑ ρ ∈ ρ₀.extensions k, formulaPotential (f ∘ ρ.fill) -
          63 * #(ρ₀.extensions k)) ^ 16 * (#ρ₀.free) ^ 25 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsub_le 16)
    _ ≤ (25 * formulaPotential (f ∘ ρ₀.fill)) ^ 16 * k ^ 25 * #(ρ₀.extensions k) ^ 16 := hpot
    _ ≤ (200 * formulaSize (f ∘ ρ₀.fill)) ^ 16 * k ^ 25 * #(ρ₀.extensions k) ^ 16 := by gcongr

/-- **Weighted-twig formula shrinkage (`Γ = 25 / 16`) on a dense subset** (after
[Paterson and Zwick, Section 2][PatersonZwick1993]): if `A ⊆ ρ₀.extensions k` contains at least
half of all extensions (`|ρ₀.extensions k| ≤ 2 * |A|`), then some `ρ ∈ A` satisfies
`(175 * L(f↾ρ) - 126) ^ 16 * |ρ₀.free| ^ 25 ≤ (400 * L(f↾ρ₀)) ^ 16 * k ^ 25`. -/
theorem exists_mem_formulaSize_sub_pow_sixteen_le (f : BooleanFunction n)
    (ρ₀ : PartialAssignment (Fin n)) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ #ρ₀.free)
    {A : Finset (PartialAssignment (Fin n))} (hAsub : A ⊆ ρ₀.extensions k)
    (hAcard : #(ρ₀.extensions k) ≤ 2 * #A) :
    ∃ ρ ∈ A,
      (175 * formulaSize (f ∘ ρ.fill) - 126) ^ 16 * (#ρ₀.free) ^ 25 ≤
        (400 * formulaSize (f ∘ ρ₀.fill)) ^ 16 * k ^ 25 := by
  set N_k := #(ρ₀.extensions k)
  have hNk_pos : 0 < N_k := by
    change 0 < #(ρ₀.extensions k)
    rw [PartialAssignment.card_extensions]
    exact Nat.mul_pos (Nat.choose_pos hk) (by positivity)
  have hAne : A.Nonempty := card_pos.1 (by omega)
  obtain ⟨ρ, hρA, hmin⟩ := exists_min_image A (fun ρ => formulaSize (f ∘ ρ.fill)) hAne
  refine ⟨ρ, hρA, ?_⟩
  set L' := formulaSize (f ∘ ρ.fill)
  set S_k := ∑ ρ' ∈ ρ₀.extensions k, formulaSize (f ∘ ρ'.fill)
  have hsumA : #A * L' ≤ S_k := by
    calc #A * L'
        = ∑ _ ∈ A, L' := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ ρ' ∈ A, formulaSize (f ∘ ρ'.fill) := sum_le_sum hmin
      _ ≤ S_k := sum_le_sum_of_subset hAsub
  have h2 : (175 * L' - 126) * N_k ≤ 2 * (175 * S_k - 63 * N_k) := by
    have h175 : 175 * L' * N_k ≤ 2 * (175 * S_k) := by nlinarith
    rw [Nat.sub_mul, Nat.mul_sub_left_distrib]
    omega
  have hpow : ((175 * L' - 126) * N_k) ^ 16 ≤ (2 * (175 * S_k - 63 * N_k)) ^ 16 :=
    Nat.pow_le_pow_left h2 16
  have havg := sum_extensions_formulaSize_sub_pow_sixteen_le f ρ₀ hk1 hk
  have hpos : 0 < N_k ^ 16 := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (175 * L' - 126) ^ 16 * (#ρ₀.free) ^ 25 * N_k ^ 16
      = ((175 * L' - 126) * N_k) ^ 16 * (#ρ₀.free) ^ 25 := by ring
    _ ≤ (2 * (175 * S_k - 63 * N_k)) ^ 16 * (#ρ₀.free) ^ 25 := Nat.mul_le_mul_right _ hpow
    _ = 2 ^ 16 * ((175 * S_k - 63 * N_k) ^ 16 * (#ρ₀.free) ^ 25) := by ring
    _ ≤ 2 ^ 16 * ((200 * formulaSize (f ∘ ρ₀.fill)) ^ 16 * k ^ 25 * N_k ^ 16) :=
        Nat.mul_le_mul_left _ havg
    _ = (400 * formulaSize (f ∘ ρ₀.fill)) ^ 16 * k ^ 25 * N_k ^ 16 := by ring

/-- **Deterministic weighted-twig formula shrinkage (`Γ = 25 / 16`)** (clean-room rational
two-weight bound, after [Paterson and Zwick, Section 2][PatersonZwick1993]): for every Boolean
function `f` on `n` bits and every `1 ≤ k ≤ n`, some partial assignment `ρ` leaving `k` inputs
free satisfies `(175 * L(f↾ρ) - 63) ^ 16 * n ^ 25 ≤ (200 * L(f)) ^ 16 * k ^ 25`. -/
theorem exists_withFree_formulaSize_sub_pow_sixteen_le (f : BooleanFunction n) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ∃ ρ ∈ PartialAssignment.withFree (Fin n) k,
      (175 * formulaSize (f ∘ ρ.fill) - 63) ^ 16 * n ^ 25 ≤
        (200 * formulaSize f) ^ 16 * k ^ 25 := by
  have hfree0 : #(PartialAssignment.empty (ι := Fin n)).free = n := by
    rw [PartialAssignment.free_empty, card_univ, Fintype.card_fin]
  have hk' : k ≤ #(PartialAssignment.empty (ι := Fin n)).free := hfree0.symm ▸ hk
  set W := PartialAssignment.withFree (Fin n) k
  have hW_pos : 0 < #W := by
    change 0 < #(PartialAssignment.withFree (Fin n) k)
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact Nat.mul_pos (Nat.choose_pos hk) (by positivity)
  obtain ⟨ρ, hρW, hmin⟩ :=
    exists_min_image W (fun ρ => formulaSize (f ∘ ρ.fill)) (card_pos.1 hW_pos)
  refine ⟨ρ, hρW, ?_⟩
  set L' := formulaSize (f ∘ ρ.fill)
  set S_k := ∑ ρ' ∈ W, formulaSize (f ∘ ρ'.fill)
  have hsumW : #W * L' ≤ S_k := by
    calc #W * L'
        = ∑ _ ∈ W, L' := by rw [sum_const, smul_eq_mul]
      _ ≤ S_k := sum_le_sum hmin
  have hsub : (175 * L' - 63) * #W ≤ 175 * S_k - 63 * #W := by
    rw [Nat.sub_mul]
    exact Nat.sub_le_sub_right (by nlinarith) _
  have havg := sum_extensions_formulaSize_sub_pow_sixteen_le f PartialAssignment.empty hk1 hk'
  have hfe : f ∘ PartialAssignment.empty.fill = f := funext fun x => by simp
  rw [hfree0, hfe] at havg
  have hpos : 0 < (#W) ^ 16 := by positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc (175 * L' - 63) ^ 16 * n ^ 25 * (#W) ^ 16
      = ((175 * L' - 63) * #W) ^ 16 * n ^ 25 := by ring
    _ ≤ (175 * S_k - 63 * #W) ^ 16 * n ^ 25 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsub 16)
    _ ≤ (200 * formulaSize f) ^ 16 * k ^ 25 * (#W) ^ 16 := havg

/-! ### Andreev's `Ω(N^{41/16} / polylog N)` formula lower bound -/

/-- **Weighted-twig Andreev reduction (`Γ = 25 / 16`)** (combining
`exists_mem_formulaSize_sub_pow_sixteen_le`, after
[Paterson and Zwick, Section 2][PatersonZwick1993], with Andreev's block-survival reduction
[Andreev, pp. 24–29][Andreev1987], [Jukna, Theorem 6.14][Jukna2012]): for every `b`-bit Boolean
function `h`, `1 ≤ b`, `1 ≤ r ≤ m`, and `2 * b ≤ 2 ^ r`, the formula size of `andreev b m`
satisfies `(175 * L(h) - 126) ^ 16 * m ^ 25 ≤ (400 * L(andreev b m)) ^ 16 * r ^ 25`. -/
theorem formulaSize_sub_pow_sixteen_mul_pow_twentyFive_le_andreev (h : BooleanFunction b)
    (hb : 1 ≤ b) {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) (hbr : 2 * b ≤ 2 ^ r) :
    (175 * formulaSize h - 126) ^ 16 * m ^ 25 ≤
      (400 * formulaSize (andreev b m)) ^ 16 * r ^ 25 := by
  simpa only [mul_pow] using
    formulaSize_sub_pow_mul_pow_le_andreev h hb hr1 hrm hbr 175 (400 ^ 16) 126 16 25
      fun hk1 hk hAsub hAcard => by
        simpa only [mul_pow] using
          exists_mem_formulaSize_sub_pow_sixteen_le (andreev b m) (andreevFixTable b m h)
            hk1 hk hAsub hAcard

private theorem threeHundredSeventyEight_mul_le_two_pow {b : ℕ} (hb : 13 ≤ b) :
    378 * b ≤ 2 ^ b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 13 := ⟨b - 13, by omega⟩
  clear hb
  induction d with
  | zero => decide
  | succ d ih =>
    calc 378 * (d + 1 + 13)
        = 378 * (d + 13) + 378 := by ring
      _ ≤ 2 * (378 * (d + 13)) := by omega
      _ ≤ 2 * 2 ^ (d + 13) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1 + 13) := by ring

/-- **Explicit weighted-twig Andreev formula lower bound** for general block sizes
`m ≥ ⌊log₂ b⌋ + 2` (from the clean-room rational `Γ = 25 / 16` two-weight twig potential after
[Paterson and Zwick, Section 2][PatersonZwick1993] and Andreev's universal parity-block
construction [Andreev, pp. 24–29][Andreev1987], [Jukna, Section 6.5, Theorem 6.14][Jukna2012]):
for all sufficiently large `b` and all `m ≥ ⌊log₂ b⌋ + 2`,
`29 ^ 16 * 2 ^ (16 * b) * m ^ 25 ≤ 200 ^ 16 * b ^ 16 * (⌊log₂ b⌋ + 2) ^ 25 * L(andreev b m) ^ 16`.
This scales as `Ω(2 ^ b * m ^ (25 / 16) / (b * (log b) ^ (25 / 16)))` in general (which is `O(N)`
when `m = Θ(log b)` and achieves `Ω(N ^ (41 / 16) / polylog N)` in the balanced regime
`m = Θ(2 ^ b / b)`..`2 ^ b`, specialized in
`two_pow_fortyOne_mul_le_formulaSize_andreev_pow_sixteen`). -/
theorem two_pow_mul_pow_twentyFive_le_formulaSize_andreev_pow_sixteen :
    ∃ B : ℕ, ∀ b ≥ B, ∀ m ≥ Nat.log 2 b + 2,
      29 ^ 16 * 2 ^ (16 * b) * m ^ 25 ≤
        200 ^ 16 * b ^ 16 * (Nat.log 2 b + 2) ^ 25 * formulaSize (andreev b m) ^ 16 := by
  obtain ⟨B₀, hB₀⟩ := exists_hard_function_formulaSize
  refine ⟨max B₀ 13, fun b hb m hm => ?_⟩
  have hb₀ : B₀ ≤ b := (le_max_left B₀ 13).trans hb
  have hb13 : 13 ≤ b := (le_max_right B₀ 13).trans hb
  obtain ⟨h, hh⟩ := hB₀ b hb₀
  set r := Nat.log 2 b + 2
  have hbr : 2 * b ≤ 2 ^ r := by
    have hlt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self one_lt_two b
    have hpow : 2 ^ r = 2 * 2 ^ (Nat.log 2 b + 1) := by
      dsimp only [r]
      rw [pow_succ']
    omega
  have handreev :=
    formulaSize_sub_pow_sixteen_mul_pow_twentyFive_le_andreev h (by omega) (by omega) hm hbr
  have hexp : 378 * b ≤ 2 ^ b := threeHundredSeventyEight_mul_le_two_pow hb13
  have hhalf : 174 * 2 ^ b ≤ 3 * b * (175 * formulaSize h - 126) := by
    rw [Nat.mul_sub_left_distrib]
    exact Nat.le_sub_of_add_le (by nlinarith only [hh, hexp])
  have hpow16 : (174 * 2 ^ b) ^ 16 ≤ (3 * b * (175 * formulaSize h - 126)) ^ 16 :=
    Nat.pow_le_pow_left hhalf 16
  have h6 : 0 < (6 : ℕ) ^ 16 := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ h6
  calc 6 ^ 16 * (29 ^ 16 * 2 ^ (16 * b) * m ^ 25)
      = (174 * 2 ^ b) ^ 16 * m ^ 25 := by
          rw [mul_pow, ← pow_mul, mul_comm b 16]
          ring
    _ ≤ (3 * b * (175 * formulaSize h - 126)) ^ 16 * m ^ 25 := Nat.mul_le_mul_right _ hpow16
    _ = (3 * b) ^ 16 * ((175 * formulaSize h - 126) ^ 16 * m ^ 25) := by ring
    _ ≤ (3 * b) ^ 16 * ((400 * formulaSize (andreev b m)) ^ 16 * r ^ 25) :=
        Nat.mul_le_mul_left _ handreev
    _ = 6 ^ 16 * (200 ^ 16 * b ^ 16 * r ^ 25 * formulaSize (andreev b m) ^ 16) := by ring

/-- **Explicit `Ω(N ^ (41 / 16) / polylog N)` Andreev formula lower bound** at block size
`m = 2 ^ b` (input length `N = (b + 1) * 2 ^ b`), directly strengthening
`Boolean.two_pow_five_mul_le_formulaSize_andreev_sq` (after
[Paterson and Zwick, Section 2][PatersonZwick1993], [Andreev, pp. 24–29][Andreev1987],
[Jukna, Theorem 6.14][Jukna2012]): for all sufficiently large `b`,
`29 ^ 16 * 2 ^ (41 * b) ≤ 200 ^ 16 * b ^ 16 * (⌊log₂ b⌋ + 2) ^ 25 * L(andreev b (2 ^ b)) ^ 16`. -/
theorem two_pow_fortyOne_mul_le_formulaSize_andreev_pow_sixteen :
    ∃ B : ℕ, ∀ b ≥ B,
      29 ^ 16 * 2 ^ (41 * b) ≤
        200 ^ 16 * b ^ 16 * (Nat.log 2 b + 2) ^ 25 * formulaSize (andreev b (2 ^ b)) ^ 16 := by
  obtain ⟨B, hB⟩ := two_pow_mul_pow_twentyFive_le_formulaSize_andreev_pow_sixteen
  refine ⟨max B 13, fun b hb => ?_⟩
  have hlog : Nat.log 2 b ≤ b := Nat.log_le_self 2 b
  have hexp := threeHundredSeventyEight_mul_le_two_pow ((le_max_right B 13).trans hb)
  have h41 : 16 * b + b * 25 = 41 * b := by ring
  simpa only [mul_assoc, ← pow_mul, ← pow_add, h41] using
    hB b ((le_max_left B 13).trans hb) (2 ^ b) (by omega)

private theorem exists_mul_pow_lt_two_pow (K d : ℕ) :
    ∃ B : ℕ, ∀ b ≥ B, K * b ^ d < 2 ^ b := by
  set M := max 4 (2 * (K + d) + 2)
  refine ⟨2 ^ M, fun b hb => ?_⟩
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb
  set m := Nat.log 2 b
  have hMm : M ≤ m := Nat.le_log_of_pow_le one_lt_two hb
  have hm4 : 4 ≤ m := (le_max_left _ _).trans hMm
  have hmKd : 2 * (K + d) + 2 ≤ m := (le_max_right _ _).trans hMm
  have hpow_le : 2 ^ m ≤ b := Nat.pow_log_le_self 2 hb_pos.ne'
  have hlt_pow : b < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two b
  have hsq : m ^ 2 ≤ 2 ^ m := Nat.sq_le_two_pow hm4
  have hexp_le : K + d * (m + 1) ≤ b := by
    have h1 : K + d * (m + 1) ≤ m ^ 2 := by nlinarith
    omega
  have hK_lt : K < 2 ^ K := Nat.lt_two_pow_self
  have hbd_le : b ^ d ≤ 2 ^ (d * (m + 1)) := by
    calc b ^ d ≤ (2 ^ (m + 1)) ^ d := Nat.pow_le_pow_left hlt_pow.le d
      _ = 2 ^ (d * (m + 1)) := by rw [← pow_mul, mul_comm]
  calc K * b ^ d
      ≤ K * 2 ^ (d * (m + 1)) := Nat.mul_le_mul_left K hbd_le
    _ < 2 ^ K * 2 ^ (d * (m + 1)) := Nat.mul_lt_mul_of_pos_right hK_lt (by positivity)
    _ = 2 ^ (K + d * (m + 1)) := (pow_add 2 K (d * (m + 1))).symm
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hexp_le

private theorem mul_add_two_le_two_pow {b : ℕ} (hb : 7 ≤ b) : b * (b + 2) ≤ 2 ^ b := by
  obtain ⟨d, rfl⟩ : ∃ d, b = d + 7 := ⟨b - 7, by omega⟩
  clear hb
  induction d with
  | zero => decide
  | succ d ih =>
    calc (d + 1 + 7) * (d + 1 + 7 + 2)
        ≤ 2 * ((d + 7) * (d + 7 + 2)) := by nlinarith
      _ ≤ 2 * 2 ^ (d + 7) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1 + 7) := by ring

/-- **Breaking the `N ^ (5 / 2)` Subbotovskaya–Andreev ceiling**
(`L(andreev b m) = ω(N ^ (5 / 2))`):
for every constant `C : ℕ`, there exists `B : ℕ` such that for all `b ≥ B` and every block size `m`
with `2 ^ b / b ≤ m ≤ 2 ^ b` (covering both the balanced input length `N = Θ(2 ^ b)` at
`m = 2 ^ b / b` and `m = 2 ^ b`), the De Morgan formula size of `andreev b m` on `N = 2 ^ b + b * m`
bits satisfies `C * N ^ 5 < L(andreev b m) ^ 2` (after
[Paterson and Zwick, Section 2][PatersonZwick1993], [Andreev, pp. 24–29][Andreev1987],
[Jukna, Section 6.5][Jukna2012]). -/
theorem exists_const_mul_pow_five_lt_formulaSize_andreev_sq (C : ℕ) :
    ∃ B : ℕ, ∀ b ≥ B, ∀ m, 2 ^ b / b ≤ m → m ≤ 2 ^ b →
      C * (2 ^ b + b * m) ^ 5 < formulaSize (andreev b m) ^ 2 := by
  obtain ⟨B₁, hB₁⟩ := two_pow_mul_pow_twentyFive_le_formulaSize_andreev_pow_sixteen
  obtain ⟨B₂, hB₂⟩ := exists_mul_pow_lt_two_pow (200 ^ 16 * 2 ^ 25 * C ^ 8) 106
  refine ⟨max (max B₁ B₂) 13, fun b hb m hmlo hmhi => ?_⟩
  have hb1 : B₁ ≤ b := ((le_max_left B₁ B₂).trans (le_max_left _ 13)).trans hb
  have hb2 : B₂ ≤ b := ((le_max_right B₁ B₂).trans (le_max_left _ 13)).trans hb
  have hb13 : 13 ≤ b := (le_max_right _ 13).trans hb
  have hlog : Nat.log 2 b ≤ b := Nat.log_le_self 2 b
  have hexp : 378 * b ≤ 2 ^ b := threeHundredSeventyEight_mul_le_two_pow hb13
  have hm_ge : Nat.log 2 b + 2 ≤ m := by
    have hbb : b * (b + 2) ≤ 2 ^ b := mul_add_two_le_two_pow (by omega)
    have hdiv : (Nat.log 2 b + 2) * b ≤ 2 ^ b := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_left b (by omega : Nat.log 2 b + 2 ≤ b + 2)).trans hbb
    exact ((Nat.le_div_iff_mul_le (by omega : 0 < b)).2 hdiv).trans hmlo
  have hpz := hB₁ b hb1 m hm_ge
  have h2bm : 2 ^ b ≤ 2 * (b * m) := by
    have hmod : 2 ^ b % b < b := Nat.mod_lt (2 ^ b) (by omega)
    have hdm : b * (2 ^ b / b) + 2 ^ b % b = 2 ^ b := Nat.div_add_mod (2 ^ b) b
    have hbm_ge : b * (2 ^ b / b) ≤ b * m := Nat.mul_le_mul_left b hmlo
    omega
  have hN_le : 2 ^ b + b * m ≤ (b + 1) * 2 ^ b := by nlinarith
  by_contra hle
  push Not at hle
  have hL16 : formulaSize (andreev b m) ^ 16 ≤ C ^ 8 * (b + 1) ^ 40 * 2 ^ (40 * b) := by
    calc formulaSize (andreev b m) ^ 16
        = (formulaSize (andreev b m) ^ 2) ^ 8 := by rw [← pow_mul]
      _ ≤ (C * (2 ^ b + b * m) ^ 5) ^ 8 := Nat.pow_le_pow_left hle 8
      _ ≤ (C * ((b + 1) * 2 ^ b) ^ 5) ^ 8 := by gcongr
      _ = C ^ 8 * (b + 1) ^ 40 * 2 ^ (40 * b) := by
          have h40 : b * (5 * 8) = 40 * b := by ring
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← mul_assoc, h40]
  have hpoly_le : b ^ 41 * (b + 1) ^ 40 * (Nat.log 2 b + 2) ^ 25 ≤ (b + 1) ^ 106 := by
    have h1 : b ^ 41 ≤ (b + 1) ^ 41 := Nat.pow_le_pow_left (by omega) 41
    have h2 : (Nat.log 2 b + 2) ^ 25 ≤ (b + 1) ^ 25 := by
      have : Nat.log 2 b + 2 ≤ b + 1 := by
        have hlt : Nat.log 2 b < b := Nat.log_lt_self 2 (by omega)
        omega
      exact Nat.pow_le_pow_left this 25
    calc b ^ 41 * (b + 1) ^ 40 * (Nat.log 2 b + 2) ^ 25
        ≤ (b + 1) ^ 41 * (b + 1) ^ 40 * (b + 1) ^ 25 := by gcongr
      _ = (b + 1) ^ 106 := by rw [← pow_add, ← pow_add]
  have h2pow_gt : 200 ^ 16 * 2 ^ 25 * C ^ 8 * (b + 1) ^ 106 < 2 ^ (b + 1) :=
    hB₂ (b + 1) (by omega)
  have h29_ge : 2 ≤ 29 ^ 16 :=
    (by omega : 2 ≤ 29).trans (Nat.le_self_pow (by decide) 29)
  have h41_split : 2 ^ (41 * b) = 2 ^ (16 * b) * (2 ^ b) ^ 25 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have h41_succ : 2 ^ (b + 1) * 2 ^ (40 * b) = 2 * 2 ^ (41 * b) := by
    rw [pow_succ', mul_assoc, ← pow_add]
    congr 2
    omega
  have hb41_eq : b ^ 41 = b ^ 25 * b ^ 16 := by rw [← pow_add]
  have h2bm_pow : (2 * (b * m)) ^ 25 = 2 ^ 25 * b ^ 25 * m ^ 25 := by
    rw [mul_pow, mul_pow, mul_assoc]
  rw [hb41_eq] at hpoly_le
  have h40_pos : 0 < 2 ^ (40 * b) := by positivity
  generalize (29 : ℕ) ^ 16 = a29 at hpz h29_ge
  generalize (200 : ℕ) ^ 16 = a200 at hpz h2pow_gt
  generalize (2 : ℕ) ^ 25 = a25 at h2pow_gt h2bm_pow
  generalize (2 : ℕ) ^ (16 * b) = p16 at hpz h41_split
  generalize (2 : ℕ) ^ (40 * b) = p40 at hL16 h41_succ h40_pos
  generalize (2 : ℕ) ^ (41 * b) = p41 at h41_split h41_succ
  generalize (2 : ℕ) ^ (b + 1) = psucc at h2pow_gt h41_succ
  generalize m ^ 25 = pm25 at hpz h2bm_pow
  generalize b ^ 16 = pb16 at hpz hpoly_le
  generalize b ^ 25 = pb25 at h2bm_pow hpoly_le
  generalize (b + 1) ^ 40 = pbp40 at hL16 hpoly_le
  generalize (b + 1) ^ 106 = pbp106 at hpoly_le h2pow_gt
  generalize (Nat.log 2 b + 2) ^ 25 = pr25 at hpz hpoly_le
  generalize C ^ 8 = c8 at hL16 h2pow_gt
  have hpow2bm : (2 ^ b) ^ 25 ≤ a25 * pb25 * pm25 :=
    h2bm_pow ▸ Nat.pow_le_pow_left h2bm 25
  have hcontra : a29 * p41 < a29 * p41 := by
    calc a29 * p41
        = a29 * p16 * (2 ^ b) ^ 25 := by rw [h41_split, mul_assoc]
      _ ≤ a29 * p16 * (a25 * pb25 * pm25) := Nat.mul_le_mul_left _ hpow2bm
      _ = (a25 * pb25) * (a29 * p16 * pm25) := by ring
      _ ≤ (a25 * pb25) * (a200 * pb16 * pr25 * formulaSize (andreev b m) ^ 16) :=
          Nat.mul_le_mul_left _ hpz
      _ ≤ (a25 * pb25) * (a200 * pb16 * pr25 * (c8 * pbp40 * p40)) := by gcongr
      _ = (a200 * a25 * c8) * (pb25 * pb16 * pbp40 * pr25) * p40 := by ring
      _ ≤ (a200 * a25 * c8 * pbp106) * p40 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly_le)
      _ < psucc * p40 := Nat.mul_lt_mul_of_pos_right h2pow_gt h40_pos
      _ = 2 * p41 := h41_succ
      _ ≤ a29 * p41 := Nat.mul_le_mul_right _ h29_ge
  exact lt_irrefl _ hcontra

end Cslib.Circuits.Boolean
