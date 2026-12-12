/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.BorderConstantDepthLowerBound
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConstantDepth
import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
import CslibFrontier.Computability.Circuit.Arithmetic.PowerSeriesHensel
import CslibFrontier.Foundations.Combinatorics.Design.ReedSolomon
import Mathlib.Algebra.CharZero.Infinite

/-!
# Unconditional `2^{n^ε}` black-box PIT for unrestricted-pole-order border constant-depth circuits

Over every field `K` of characteristic zero (`[Field K] [CharZero K]`), the **exact same** explicit
hitting set `constantDepthHittingSet K c t n`
(`CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConstantDepth`) of cardinality at
most `2 ^ (n ^ (1 / t))` (or `2 ^ (n ^ ε)` at `t = ⌈ε⁻¹⌉₊`) unconditionally hits every nonzero
`P : MvPolynomial (Fin n) K` approximated (`Approximates F.polynomial P`, with **completely
unrestricted Laurent pole order** over `K⸨X⸩`) by:

1. an `SPFormula K⸨X⸩ n` of `productDepth ≤ Δ` and `nodeCount ≤ n ^ c`;
2. a simple `SPCircuit K⸨X⸩ n` of `productDepth ≤ Δ` and `size ≤ n ^ c`
   (at exponent `c' = (c + 2) * (2 * Δ + 1)`);
3. an **unrestricted multigraph** `SPCircuit K⸨X⸩ n` of `productDepth ≤ Δ` and
   `wireCount + size ≤ n ^ c` (at exponent `c' = (c + 2) * (2 * Δ + 1)`).

## Relation to `HittingSet.ConstantDepth`

`CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.ConstantDepth` proves unconditional
subexponential hitting sets for exact constant-depth formulas and simple circuits over fields of
characteristic zero, combining [LimayeSrinivasanTavenas2021], [ChouKumarSolomon2019], and
[BhattacharjeeEtAl2025]. Here, combining `BorderConstantDepthLowerBound` with border
constant-depth root extraction lifts those hitting sets to **unrestricted-pole-order** border
formulas and circuits (both simple and multigraph) in constant depth, with no Laurent pole-order
bound.

## Critical anti-aliasing detail

In `SPFormula.exists_approximates_of_root`, the Lagrange-inversion parameters `(j, x₀, α, c)` are
extracted from the limit polynomial `H_P` over `K`, while the formula-interpolation operators
(`coeffLast`, `lowPartFormula`) are invoked on `H_F` over `K⸨X⸩` using `H_F`'s (and intermediate
formulas') own `nodeCount` — **not** `H_P.totalDegree` — preventing aliasing from arbitrarily
high-degree `O(X)` error terms in `H_F.polynomial`.

## Main results

* `Cslib.Circuits.Arithmetic.exists_border_root_formula_of_generator_vanishing`: Nisan–Wigderson
  hybrid reduction for unrestricted-pole-order border formulas.
* `Cslib.Circuits.Arithmetic.SPFormula.exists_approximates_of_root`: characteristic-zero
  constant-depth border root extraction (`Δ → Δ + 1`, `nodeCount ≤ rootCost H_F.nodeCount D`).
* `Cslib.Circuits.Arithmetic.isHittingSet_generatorHittingSet_of_border_hard`: border hardness to
  hitting-set bridge.
* `Cslib.Circuits.Arithmetic.eventually_isHittingSet_constantDepthHittingSet_border`,
  `Cslib.Circuits.Arithmetic.eventually_isHittingSet_constantDepthHittingSet_border_circuit`,
  `Cslib.Circuits.Arithmetic.eventually_isHittingSet_constantDepthHittingSet_border_wireCount`:
  hitting theorems at `t ≥ 1`.
* `Cslib.Circuits.Arithmetic.eventually_isHittingSet_constantDepthHittingSet_border_rpow`,
  `Cslib.Circuits.Arithmetic.eventually_isHittingSet_constantDepthHittingSet_border_circuit_rpow`,
  `Cslib.Circuits.Arithmetic.eventually_isHittingSet_constantDepthHittingSet_border_wireCount_rpow`:
  combined hitting and `≤ 2 ^ (n ^ ε)` cardinality theorems for every real `ε > 0`.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021], ECCC TR21-081 rev. 1, Corollary 6
* [C.-N. Chou, M. Kumar, N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019], Theorem 2.3 and Lemma 7.1
* [S. Bhattacharjee, M. Kumar, S. Rai, V. Ramanathan, R. Saptharishi, S. Saraf, *Closure under
  factorization from a result of Furstenberg*][BhattacharjeeEtAl2025], Theorem 4.1 (unrefereed
  preprint)
* [M. A. Forbes, *Low-depth algebraic circuit lower bounds over any field*][Forbes2024], Cor. 27
* [J. A. Grochow, *Unifying known lower bounds via geometric complexity theory*][Grochow2015]
* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Filter Finset MvPolynomial ConstantDepthHittingSet
open scoped LaurentSeries PowerSeries

/-! ### Private characteristic-zero helper -/

section Helpers

variable {K : Type*} [CommRing K]

private theorem charZero_laurentSeries [CharZero K] : CharZero K⸨X⸩ :=
  ⟨fun a b hab => by
    have h : (HahnSeries.C (a : K) : K⸨X⸩) = HahnSeries.C (b : K) := by
      simpa only [map_natCast] using hab
    exact Nat.cast_injective (HahnSeries.C_injective h)⟩

private theorem nodeCount_ofSparse_X_or_C_le_two {R : Type*} [CommSemiring R] [Nontrivial R]
    {m : ℕ} {p : MvPolynomial (Fin m) R} (h : (∃ x, p = X x) ∨ ∃ c, p = C c) :
    (SPFormula.ofSparse p).nodeCount ≤ 3 := by
  classical
  rcases h with ⟨x, rfl⟩ | ⟨c, rfl⟩
  · have hsup : #(X x : MvPolynomial (Fin m) R).support ≤ 1 := by
      rw [support_X, card_singleton]
    have hdeg : (X x : MvPolynomial (Fin m) R).totalDegree ≤ 1 := totalDegree_X_le x
    exact (SPFormula.nodeCount_ofSparse_le _).trans (by
      exact Nat.add_le_add_right (Nat.mul_le_mul hsup (Nat.add_le_add_right hdeg 1)) 1)
  · have hsup : #(C c : MvPolynomial (Fin m) R).support ≤ 1 :=
      (card_le_card (support_monomial_subset (s := 0) (a := c))).trans_eq (card_singleton _)
    have hdeg : (C c : MvPolynomial (Fin m) R).totalDegree = 0 := totalDegree_C c
    exact (SPFormula.nodeCount_ofSparse_le _).trans (by
      rw [hdeg]
      exact Nat.add_le_add_right (by omega) 1)

private theorem approximates_of_powerSeries {σ : Type*} (Qps : MvPolynomial σ K⟦X⟧) :
    Approximates (MvPolynomial.map (HahnSeries.ofPowerSeries ℤ K) Qps)
      (MvPolynomial.map PowerSeries.constantCoeff Qps) := by
  intro d i hi
  rw [coeff_map, coeff_map]
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceIte, ← PowerSeries.coeff_zero_eq_constantCoeff]
    exact HahnSeries.ofPowerSeries_apply_coeff (Qps.coeff d) 0
  · simp only [h0, ↓reduceIte]
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    change (n : ℤ) = i at hn
    omega

private theorem lt_two_mul_dim_pow {t : ℕ} (ht : 1 ≤ t) (n : ℕ) :
    n < (2 * dim t n) ^ (8 * t) := by
  have hL := Nat.lt_mul_div_succ (Nat.log 2 n) (by omega : 0 < 8 * t)
  calc n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
    _ ≤ 2 ^ ((Nat.log 2 n / (8 * t) + 1) * (8 * t)) :=
        Nat.pow_le_pow_right two_pos (by rw [mul_comm]; omega)
    _ = (2 * dim t n) ^ (8 * t) := by rw [pow_mul, dim, pow_succ, mul_comm]

private theorem map_iterate_derivative {A B : Type*} [CommSemiring A] [CommSemiring B]
    (φ : A →+* B) (j : ℕ) (p : Polynomial A) :
    (Polynomial.derivative^[j] p).map φ = Polynomial.derivative^[j] (p.map φ) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply, ih, Polynomial.derivative_map]

private theorem map_taylor {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (r : A) (p : Polynomial A) :
    (Polynomial.taylor r p).map φ = Polynomial.taylor (φ r) (p.map φ) := by
  have h : (Polynomial.mapRingHom φ).comp (Polynomial.taylorAlgHom r).toRingHom =
      (Polynomial.taylorAlgHom (φ r)).toRingHom.comp (Polynomial.mapRingHom φ) :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  exact RingHom.congr_fun h p

private noncomputable def lagrangeRootEval {R : Type*} [CommRing R] {N : ℕ}
    (j D : ℕ) (x₀ : Fin N → R) (α cInv : R) (invNat : ℕ → R)
    (H : MvPolynomial (Fin (N + 1)) R) : MvPolynomial (Fin N) R :=
  let Q : Polynomial (MvPolynomial (Fin N) R) :=
    Polynomial.taylor (C α)
      ((Polynomial.derivative^[j] (lastVariableEquiv R N H)).map
        (shift x₀ : _ →ₐ[R] _).toRingHom)
  let G₀ : Polynomial (MvPolynomial (Fin N) R) := Polynomial.X - Polynomial.C (C cInv) * Q
  let S : MvPolynomial (Fin N) R :=
    ∑ m ∈ range (2 * (D + 1)), C (invNat m) * (G₀ ^ (m + 1)).coeff m
  shift (fun i => -x₀ i) (truncateTotalDegree D S + C α)

private theorem map_lagrangeRootEval {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {N : ℕ} (j D : ℕ) (x₀ : Fin N → R) (α cInv : R) (invNat : ℕ → R)
    (H : MvPolynomial (Fin (N + 1)) R) :
    MvPolynomial.map φ (lagrangeRootEval j D x₀ α cInv invNat H) =
      lagrangeRootEval j D (φ ∘ x₀) (φ α) (φ cInv) (φ ∘ invNat) (MvPolynomial.map φ H) := by
  dsimp only [lagrangeRootEval]
  have hQ : (Polynomial.taylor (C α)
      ((Polynomial.derivative^[j] (lastVariableEquiv R N H)).map
        (shift x₀ : _ →ₐ[R] _).toRingHom)).map (MvPolynomial.map φ) =
      Polynomial.taylor (C (φ α))
        ((Polynomial.derivative^[j] (lastVariableEquiv S N (MvPolynomial.map φ H))).map
          (shift (φ ∘ x₀) : _ →ₐ[S] _).toRingHom) := by
    rw [map_taylor, map_C, Polynomial.map_map]
    have hcomp : (MvPolynomial.map φ).comp (shift x₀ : _ →ₐ[R] _).toRingHom =
        (shift (φ ∘ x₀) : _ →ₐ[S] _).toRingHom.comp (MvPolynomial.map φ) :=
      RingHom.ext (map_shift_ringHom φ x₀)
    rw [hcomp, ← Polynomial.map_map, map_iterate_derivative, map_lastVariableEquiv]
  rw [map_shift_ringHom, map_add, map_truncateTotalDegree, map_C, map_sum,
    show φ ∘ (fun i => -x₀ i) = fun i => -(φ ∘ x₀) i from funext fun i => map_neg φ (x₀ i)]
  have hsum : ∑ m ∈ range (2 * (D + 1)),
      MvPolynomial.map φ (C (invNat m) *
        ((Polynomial.X - Polynomial.C (C cInv) * Polynomial.taylor (C α)
          ((Polynomial.derivative^[j] (lastVariableEquiv R N H)).map
            (shift x₀ : _ →ₐ[R] _).toRingHom)) ^ (m + 1)).coeff m) =
      ∑ m ∈ range (2 * (D + 1)),
        C ((φ ∘ invNat) m) *
          ((Polynomial.X - Polynomial.C (C (φ cInv)) * Polynomial.taylor (C (φ α))
            ((Polynomial.derivative^[j] (lastVariableEquiv S N (MvPolynomial.map φ H))).map
              (shift (φ ∘ x₀) : _ →ₐ[S] _).toRingHom)) ^ (m + 1)).coeff m := by
    refine sum_congr rfl fun m _ => ?_
    rw [map_mul, map_C, ← Polynomial.coeff_map, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C, map_C, hQ]
    rfl
  rw [hsum]

private theorem exists_lagrangeRootEval_eq {F : Type*} [Field F] [CharZero F] {N : ℕ}
    {H : MvPolynomial (Fin (N + 1)) F} (hH : H ≠ 0) {f : MvPolynomial (Fin N) F}
    (hroot : aeval (Fin.lastCases f X : Fin (N + 1) → MvPolynomial (Fin N) F) H = 0) :
    ∃ (j : ℕ) (x₀ : Fin N → F) (α c : F),
      lagrangeRootEval j f.totalDegree x₀ α c⁻¹ (fun m => ((m : F) + 1)⁻¹) H = f := by
  obtain ⟨j, x₀, -, hshift⟩ := exists_shift_eq_truncate_sum_of_aeval_lastCases hH hroot
  set α := eval x₀ f
  set Q := Polynomial.taylor (C α)
    ((Polynomial.derivative^[j] (lastVariableEquiv F N H)).map
      (shift x₀ : _ →ₐ[F] _).toRingHom)
  set c := constantCoeff (Q.coeff 1)
  refine ⟨j, x₀, α, c, ?_⟩
  have hD := hshift f.totalDegree le_rfl
  dsimp only [lagrangeRootEval]
  simp only [← smul_eq_C_mul]
  rw [add_comm, ← hD, shift_neg_shift]

private theorem polynomial_substFormula_shift {R : Type*} [Field R] {n : ℕ}
    (a : Fin n → R) (F : SPFormula R n) :
    (SPFormula.substFormula (SPFormula.affineInput id (fun _ => 1) a) F).polynomial =
      shift a F.polynomial := by
  simp only [SPFormula.polynomial_substFormula, SPFormula.polynomial_affineInput, id, C_1, one_mul]
  rfl

private noncomputable def lagrangeRootFormula {R : Type*} [Field R] [CharZero R] {N : ℕ}
    (j D : ℕ) (x₀ : Fin N → R) (α c : R) (F : SPFormula R (N + 1)) : SPFormula R N :=
  let QF := SPFormula.substFormula (SPFormula.affineInput id (fun _ => 1) (Fin.lastCases α x₀))
    (SPFormula.derivLast j F)
  let G₀ : SPFormula R (N + 1) := SPFormula.add ![1, -c⁻¹] ![.input (Fin.last N), QF]
  let Pm : ℕ → SPFormula R (N + 1) := fun m => SPFormula.prodOn (range (m + 1)) fun _ => G₀
  let S : SPFormula R N := SPFormula.sumOn (range (2 * (D + 1))) (fun m => ((m : R) + 1)⁻¹)
    fun m => SPFormula.coeffLast m (Pm m).nodeCount (Pm m)
  let L := SPFormula.lowPartFormula D S.nodeCount S
  let T : SPFormula R N := SPFormula.add ![1, 1] ![L, SPFormula.const α]
  SPFormula.substFormula (SPFormula.affineInput id (fun _ => 1) fun i => -x₀ i) T

private theorem lagrangeRootFormula_spec {R : Type*} [Field R] [CharZero R] {N : ℕ}
    (j D : ℕ) (x₀ : Fin N → R) (α c : R) (F : SPFormula R (N + 1)) :
    (lagrangeRootFormula j D x₀ α c F).polynomial =
      lagrangeRootEval j D x₀ α c⁻¹ (fun m => ((m : R) + 1)⁻¹) F.polynomial ∧
    (lagrangeRootFormula j D x₀ α c F).productDepth ≤ F.productDepth + 1 ∧
    (lagrangeRootFormula j D x₀ α c F).nodeCount ≤ SPFormula.rootCost F.nodeCount D := by
  classical
  dsimp only [lagrangeRootFormula]
  set QF := SPFormula.substFormula (SPFormula.affineInput id (fun _ => 1) (Fin.lastCases α x₀))
    (SPFormula.derivLast j F) with hQF
  set G₀ : SPFormula R (N + 1) := SPFormula.add ![1, -c⁻¹] ![.input (Fin.last N), QF] with hG₀
  set Pm : ℕ → SPFormula R (N + 1) := fun m => SPFormula.prodOn (range (m + 1)) fun _ => G₀ with hPm
  set S : SPFormula R N := SPFormula.sumOn (range (2 * (D + 1))) (fun m => ((m : R) + 1)⁻¹)
    fun m => SPFormula.coeffLast m (Pm m).nodeCount (Pm m) with hS
  set L := SPFormula.lowPartFormula D S.nodeCount S with hL
  set T : SPFormula R N := SPFormula.add ![1, 1] ![L, SPFormula.const α] with hT
  refine ⟨?_, ?_, ?_⟩
  · set Q := Polynomial.taylor (C α)
      ((Polynomial.derivative^[j] (lastVariableEquiv R N F.polynomial)).map
        (shift x₀ : _ →ₐ[R] _).toRingHom)
    have hQFp : lastVariableEquiv R N QF.polynomial = Q := by
      rw [hQF, polynomial_substFormula_shift, lastVariableEquiv_shift,
        SPFormula.lastVariableEquiv_derivLast]
    have hG₀p : lastVariableEquiv R N G₀.polynomial = Polynomial.X - Polynomial.C (C c⁻¹) * Q := by
      simp [hG₀, Fin.sum_univ_two, lastVariableEquiv_X_last, hQFp]; ring
    have hSp : S.polynomial = ∑ m ∈ range (2 * (D + 1)), C (((m : R) + 1)⁻¹) *
        ((Polynomial.X - Polynomial.C (C c⁻¹) * Q) ^ (m + 1)).coeff m := by
      rw [hS, SPFormula.polynomial_sumOn]
      refine sum_congr rfl fun m _ => ?_
      rw [SPFormula.coeffLast, SPFormula.polynomial_coeffLastNodes _
          ((degreeOf_le_totalDegree _ _).trans (SPFormula.totalDegree_polynomial_le_nodeCount _)),
        hPm, SPFormula.polynomial_prodOn, map_prod, prod_const, card_range, hG₀p]
    have hTp : T.polynomial = truncateTotalDegree D S.polynomial + C α := by
      simp only [hT, SPFormula.polynomial_add, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, C_1, one_mul, SPFormula.polynomial_const, hL,
        SPFormula.polynomial_lowPartFormula (SPFormula.totalDegree_polynomial_le_nodeCount S),
        sum_homogeneousComponent_eq_truncateTotalDegree]
    rw [polynomial_substFormula_shift, hTp, hSp]
    rfl
  · have hQFd : QF.productDepth ≤ F.productDepth :=
      (SPFormula.productDepth_substFormula_le (B := 0)
        (fun k => (SPFormula.productDepth_affineInput _ _ _ k).le) _).trans
        ((add_zero _).trans_le (SPFormula.productDepth_derivLast_le j F))
    have hG₀d : G₀.productDepth ≤ F.productDepth := by
      simp [hG₀, SPFormula.productDepth_add, Fin.forall_fin_two, hQFd]
    have hSd : S.productDepth ≤ F.productDepth + 1 := SPFormula.productDepth_sumOn_le _ fun m _ =>
      (SPFormula.productDepth_coeffLast_le _ _ _).trans
        (SPFormula.productDepth_prodOn_le fun _ _ => hG₀d)
    have hLd : L.productDepth ≤ F.productDepth + 1 :=
      (SPFormula.productDepth_lowPartFormula_le _ _ _).trans hSd
    have hTd : T.productDepth ≤ F.productDepth + 1 := by
      simp [hT, SPFormula.productDepth_add, Fin.forall_fin_two, hLd]
    exact ((SPFormula.productDepth_substFormula_le (B := 0)
      (fun k => (SPFormula.productDepth_affineInput _ _ _ k).le) _).trans_eq (add_zero _)).trans hTd
  · set s := F.nodeCount
    have hpos : 0 < (D + 1) * (s + 1) ^ 2 :=
      Nat.mul_pos (Nat.succ_pos D) (Nat.pow_pos (Nat.succ_pos s))
    have hDer : (SPFormula.derivLast j F).nodeCount ≤ 3 * (s + 1) * s + 2 :=
      SPFormula.nodeCount_derivLast_le j F
    have hQFn : QF.nodeCount ≤ (SPFormula.derivLast j F).nodeCount * 3 :=
      SPFormula.nodeCount_substFormula_le (fun k => (SPFormula.nodeCount_affineInput _ _ _ k).le)
        (by decide) _
    have hG₀b : G₀.nodeCount ≤ 44 * (s + 1) ^ 2 := by
      simp only [hG₀, Formula.nodeCount_gate, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Formula.nodeCount_input]
      nlinarith only [hDer, hQFn]
    have hcL : ∀ m ∈ range (2 * (D + 1)),
        (SPFormula.coeffLast m (Pm m).nodeCount (Pm m)).nodeCount ≤
          3 * (89 * ((D + 1) * (s + 1) ^ 2)) ^ 2 := by
      intro m hm
      have hm' : m + 1 ≤ 2 * (D + 1) := mem_range.1 hm
      have hP : (Pm m).nodeCount ≤ 89 * ((D + 1) * (s + 1) ^ 2) := by
        rw [hPm, SPFormula.nodeCount_prodOn, sum_const, card_range, smul_eq_mul]
        calc (m + 1) * G₀.nodeCount + 1 ≤ 2 * (D + 1) * (44 * (s + 1) ^ 2) + 1 := by gcongr
          _ ≤ 89 * ((D + 1) * (s + 1) ^ 2) := by nlinarith only [hpos]
      calc (SPFormula.coeffLast m (Pm m).nodeCount (Pm m)).nodeCount
          ≤ ((Pm m).nodeCount + 1) * (Pm m).nodeCount + 1 := SPFormula.nodeCount_coeffLast_le _ _ _
        _ ≤ (89 * ((D + 1) * (s + 1) ^ 2) + 1) * (89 * ((D + 1) * (s + 1) ^ 2)) + 1 := by
          gcongr
        _ ≤ 3 * (89 * ((D + 1) * (s + 1) ^ 2)) ^ 2 := by nlinarith only [hpos]
    have hSb : S.nodeCount ≤ 47527 * ((D + 1) ^ 3 * (s + 1) ^ 4) := by
      have hpos' : 0 < (D + 1) ^ 3 * (s + 1) ^ 4 :=
        Nat.mul_pos (Nat.pow_pos (Nat.succ_pos D)) (Nat.pow_pos (Nat.succ_pos s))
      rw [hS, SPFormula.nodeCount_sumOn]
      calc _ ≤ #(range (2 * (D + 1))) • (3 * (89 * ((D + 1) * (s + 1) ^ 2)) ^ 2) + 1 :=
            Nat.add_le_add_right (sum_le_card_nsmul _ _ _ hcL) 1
        _ = 47526 * ((D + 1) ^ 3 * (s + 1) ^ 4) + 1 := by rw [card_range, smul_eq_mul]; ring
        _ ≤ _ := by omega
    have hS1 : 1 ≤ S.nodeCount := by simp [hS, SPFormula.nodeCount_sumOn]
    have hTn : T.nodeCount = L.nodeCount + 2 := by
      simp [hT, Formula.nodeCount_gate, Fin.sum_univ_two]
    have hLn : L.nodeCount ≤ (S.nodeCount + 1) * (3 * S.nodeCount) + 1 :=
      SPFormula.nodeCount_lowPartFormula_le _ _ _
    calc _ ≤ T.nodeCount * 3 :=
          SPFormula.nodeCount_substFormula_le
            (fun k => (SPFormula.nodeCount_affineInput _ _ _ k).le) (by decide) _
      _ ≤ ((S.nodeCount + 1) * (3 * S.nodeCount) + 1 + 2) * 3 := by omega
      _ ≤ 27 * S.nodeCount ^ 2 := by nlinarith only [hS1]
      _ ≤ 27 * (47527 * ((D + 1) ^ 3 * (s + 1) ^ 4)) ^ 2 := by gcongr
      _ = (27 * 47527 ^ 2) * ((s + 1) ^ 8 * (D + 1) ^ 6) := by ring
      _ ≤ 2 ^ 36 * ((s + 1) ^ 8 * (D + 1) ^ 6) := Nat.mul_le_mul_right _ (by decide)
      _ = SPFormula.rootCost s D := by simp only [SPFormula.rootCost]; ring

end Helpers

/-! ### Border Nisan–Wigderson hybrid reduction -/

/-- **Border Nisan–Wigderson hybrid reduction**: if `f` is multilinear, any two blocks meet in at
most `a` points, `Approximates F.polynomial P` with `P ≠ 0`, and `P` vanishes on the generator
`nwGenerator f S`, then there exist `H_F : SPFormula K⸨X⸩ (m + 1)` (`productDepth ≤ Δ + 1`,
`nodeCount ≤ F.nodeCount * (2 ^ a * (a + 1) + 2)`) and nonzero `H_P : MvPolynomial (Fin (m + 1)) K`
with `Approximates H_F.polynomial H_P` and `aeval (Fin.lastCases f X) H_P = 0`. -/
theorem exists_border_root_formula_of_generator_vanishing {K L : Type*} [Field K] [Infinite K]
    [DecidableEq L] {m n a Δ : ℕ} {f : MvPolynomial (Fin m) K} (hmul : ∀ i, f.degreeOf i ≤ 1)
    {S : Fin n → (Fin m ↪ L)}
    (hS : ∀ i j, i ≠ j → #(univ.map (S i) ∩ univ.map (S j)) ≤ a)
    {F : SPFormula K⸨X⸩ n} (hΔ : F.productDepth ≤ Δ) {P : MvPolynomial (Fin n) K}
    (happrox : Approximates F.polynomial P) (hP : P ≠ 0)
    (hvan : aeval (nwGenerator f S) P = 0) :
    ∃ (H_F : SPFormula K⸨X⸩ (m + 1)) (H_P : MvPolynomial (Fin (m + 1)) K),
      H_F.productDepth ≤ Δ + 1 ∧
      H_F.nodeCount ≤ F.nodeCount * (2 ^ a * (a + 1) + 2) ∧
      Approximates H_F.polynomial H_P ∧
      H_P ≠ 0 ∧ aeval (Fin.lastCases f X) H_P = 0 := by
  classical
  obtain ⟨G, hne, hroot, hG⟩ := exists_hybrid_of_generator_vanishing hmul hS hP hvan
  let G_L : Fin n → MvPolynomial (Fin (m + 1)) K⸨X⸩ := fun j => MvPolynomial.map HahnSeries.C (G j)
  let Fs : Fin n → SPFormula K⸨X⸩ (m + 1) := fun j => SPFormula.ofSparse (G_L j)
  refine ⟨SPFormula.substFormula Fs F, aeval G P, ?_, ?_, ?_, hne, hroot⟩
  · exact (SPFormula.productDepth_substFormula_le
      (fun j => SPFormula.productDepth_ofSparse_le _) F).trans (Nat.add_le_add_right hΔ 1)
  · refine SPFormula.nodeCount_substFormula_le (fun j => ?_) (by omega) F
    rcases (hG j).right with ⟨h1, h2⟩ | hXC
    · exact (SPFormula.nodeCount_ofSparse_le (G_L j)).trans <|
        Nat.add_le_add_right (Nat.mul_le_mul ((card_le_card (support_map_subset _ _)).trans h1)
          (Nat.add_le_add_right ((Finset.sup_mono (support_map_subset _ _)).trans h2) 1)) 1
          |>.trans (by omega)
    · have hXCL : (∃ x, G_L j = X x) ∨ ∃ c, G_L j = C c :=
        hXC.imp (fun ⟨x, hx⟩ => ⟨x, by simp only [G_L, hx, map_X]⟩)
          (fun ⟨c, hc⟩ => ⟨HahnSeries.C c, by simp only [G_L, hc, map_C]⟩)
      have hpos : 1 ≤ 2 ^ a * (a + 1) := Nat.mul_pos (Nat.two_pow_pos a) (Nat.succ_pos a)
      exact (nodeCount_ofSparse_X_or_C_le_two hXCL).trans (by omega)
  · rw [SPFormula.polynomial_substFormula]
    simpa only [Fs, SPFormula.polynomial_ofSparse, G_L] using
      happrox.aeval fun j => approximates_map_C (G j)

/-! ### Characteristic-zero constant-depth border root extraction -/

/-- **Characteristic-zero constant-depth border root extraction** (unrestricted Laurent pole
order): given `Approximates H_F.polynomial H_P` with `H_P ≠ 0` and `H_P(x, f(x)) = 0`, there exists
`G_F : SPFormula K⸨X⸩ N` with `Approximates G_F.polynomial f`, `G_F.productDepth ≤ Δ + 1`, and
`G_F.nodeCount ≤ rootCost H_F.nodeCount f.totalDegree`. -/
theorem SPFormula.exists_approximates_of_root {K : Type*} [Field K] [CharZero K] {N Δ : ℕ}
    {H_F : SPFormula K⸨X⸩ (N + 1)} (hΔ : H_F.productDepth ≤ Δ)
    {H_P : MvPolynomial (Fin (N + 1)) K} (happrox : Approximates H_F.polynomial H_P)
    (hHP : H_P ≠ 0) {f : MvPolynomial (Fin N) K}
    (hroot : aeval (Fin.lastCases f X : Fin (N + 1) → MvPolynomial (Fin N) K) H_P = 0) :
    ∃ G_F : SPFormula K⸨X⸩ N, Approximates G_F.polynomial f ∧ G_F.productDepth ≤ Δ + 1 ∧
      G_F.nodeCount ≤ rootCost H_F.nodeCount f.totalDegree := by
  have : CharZero K⸨X⸩ := charZero_laurentSeries
  obtain ⟨j, x₀, α, c, hrec⟩ := exists_lagrangeRootEval_eq hHP hroot
  obtain ⟨hpoly, hdepth, hnode⟩ :=
    lagrangeRootFormula_spec j f.totalDegree (HahnSeries.C ∘ x₀) (HahnSeries.C α)
      (HahnSeries.C c) H_F
  refine ⟨lagrangeRootFormula j f.totalDegree (HahnSeries.C ∘ x₀) (HahnSeries.C α)
    (HahnSeries.C c) H_F, ?_, hdepth.trans (Nat.add_le_add_right hΔ 1), hnode⟩
  obtain ⟨Hps, hHps_L, hHps_P⟩ := happrox.exists_powerSeries_eq
  have hbase := approximates_of_powerSeries
    (lagrangeRootEval j f.totalDegree (PowerSeries.C ∘ x₀) (PowerSeries.C α) (PowerSeries.C c⁻¹)
      (fun m => PowerSeries.C (((m : K) + 1)⁻¹)) Hps)
  simp only [map_lagrangeRootEval, hHps_L, hHps_P, Function.comp_def, HahnSeries.ofPowerSeries_C,
    PowerSeries.constantCoeff_C, map_inv₀, map_add, map_natCast, map_one, hrec] at hbase
  rwa [hpoly]

/-! ### Border hardness-to-hitting-set & unconditional `2^{n^ε}` border constant-depth PIT -/

/-- **Border hardness gives hitting sets for unrestricted-pole-order border constant-depth
formulas** over any `[CharZero K]` field. -/
theorem isHittingSet_generatorHittingSet_of_border_hard {K L : Type*} [Field K] [CharZero K]
    [Fintype L] [DecidableEq L] {m n : ℕ} {f : MvPolynomial (Fin m) K}
    (hmul : ∀ i, f.degreeOf i ≤ 1) {d : ℕ} (hd : f.totalDegree ≤ d)
    {S : Fin n → (Fin m ↪ L)} {a : ℕ}
    (hS : ∀ i j, i ≠ j → #(univ.map (S i) ∩ univ.map (S j)) ≤ a) {Δ s : ℕ}
    (hhard : ∀ G : SPFormula K⸨X⸩ m, Approximates G.polynomial f → G.productDepth ≤ Δ + 2 →
      SPFormula.rootCost (s * (2 ^ a * (a + 1) + 2)) d < G.nodeCount) :
    IsHittingSet (generatorHittingSet f S (s * d))
      {p | ∃ F : SPFormula K⸨X⸩ n, Approximates F.polynomial p ∧
        F.productDepth ≤ Δ ∧ F.nodeCount ≤ s} := by
  classical
  rintro p ⟨F, happrox, hΔ, hs⟩ hp0
  by_cases hvan : aeval (nwGenerator f S) p = 0
  · obtain ⟨H_F, H_P, hHFΔ, hHFsize, hHapprox, hHP0, hHroot⟩ :=
      exists_border_root_formula_of_generator_vanishing hmul hS hΔ happrox hp0 hvan
    obtain ⟨G_F, hGf, hGΔ, hGsize⟩ :=
      SPFormula.exists_approximates_of_root hHFΔ hHapprox hHP0 hHroot
    exact absurd (hGsize.trans (SPFormula.rootCost_mono
      (hHFsize.trans (Nat.mul_le_mul_right _ hs)) hd)) (hhard G_F hGf hGΔ).not_ge
  · have hdeg : p.totalDegree ≤ s :=
      (totalDegree_le_of_approximates happrox).trans
        (F.totalDegree_polynomial_le_nodeCount.trans hs)
    exact exists_mem_generatorHittingSet_of_aeval_ne_zero hd hdeg hvan

/-- **Unconditional subexponential hitting sets for unrestricted-pole-order border constant-depth
formulas** over every `[CharZero K]` field: the exact same explicit
`constantDepthHittingSet K c t n` hits every nonzero `p` approximated by an `SPFormula K⸨X⸩ n` of
`productDepth ≤ Δ` and `nodeCount ≤ n ^ c`. -/
theorem eventually_isHittingSet_constantDepthHittingSet_border (K : Type*) [Field K] [CharZero K]
    (Δ c t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, IsHittingSet (constantDepthHittingSet K c t n)
      {p | ∃ F : SPFormula K⸨X⸩ n, Approximates F.polynomial p ∧
        F.productDepth ≤ Δ ∧ F.nodeCount ≤ n ^ c} := by
  set B : ℕ := 2 ^ (8 * t + 1) * (8 * t + 1 + 1) + 2
  have htend_log : Tendsto (fun n => Nat.log 2 n / (8 * t)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 ^ (8 * t * b), fun n hn =>
      (Nat.le_div_iff_mul_le (by omega)).mpr
        (by rw [mul_comm]; exact Nat.le_log_of_pow_le one_lt_two hn)⟩
  have htend_dim : Tendsto (dim t) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.lt_two_pow_self.le) htend_log
  obtain ⟨ν₀, hν₀⟩ :=
    SPFormula.exists_forall_pow_lt_nodeCount_of_approximates_imm_loglog (Δ + 2) (64 * t * c + 7)
  filter_upwards [htend_dim.eventually (eventually_ge_atTop ν₀),
    htend_dim.eventually (eventually_ge_atTop (max 4 (2 ^ 36 * (B + 1) ^ 8 * 2 ^ (64 * t * c)))),
    eventually_ge_atTop 1] with n hν_lb hν_big hn1
  set ν := dim t n
  set δ := depth t n
  have hlt_n : n < (2 * ν) ^ (8 * t) := lt_two_mul_dim_pow ht n
  have hprime : max (numVars t n) 2 ≤ prime t n :=
    (Nat.find_spec (Nat.exists_infinite_primes (max (numVars t n) 2))).left
  have hle_prime : n ≤ prime t n ^ (8 * t + 2) := by
    have hν4 : 4 ≤ ν := (le_max_left _ _).trans hν_big
    have hδ1 : 1 ≤ δ := Nat.le_log_of_pow_le one_lt_two (Nat.le_log_of_pow_le one_lt_two hν4)
    have hq : ν * ν ≤ prime t n :=
      le_trans (Nat.le_mul_of_pos_left _ hδ1)
        (le_trans (le_max_left (numVars t n) 2) hprime)
    calc n ≤ (2 * ν) ^ (8 * t) := hlt_n.le
      _ ≤ (ν * ν) ^ (8 * t) := by gcongr; omega
      _ ≤ (ν * ν) ^ (8 * t + 2) :=
        Nat.pow_le_pow_right (Nat.mul_pos (by omega) (by omega)) (by omega)
      _ ≤ prime t n ^ (8 * t + 2) := by gcongr
  have hmul : ∀ v : Fin (numVars t n), (immFormula K ν δ).polynomial.degreeOf v ≤ 1 := fun v =>
    (isSetMultilinear_immFormula (K := K) ν).isSetMultilinear_polynomial.degreeOf_le_one v
  have hdeg : (immFormula K ν δ).polynomial.totalDegree ≤ δ := by
    simpa only [card_univ, Fintype.card_fin] using
      (isSetMultilinear_immFormula (K := K) (d := δ) ν).isSetMultilinear_polynomial.totalDegree_le
  have hS : ∀ i j : Fin n, i ≠ j →
      #(univ.map (block t n i) ∩ univ.map (block t n j)) ≤ 8 * t + 1 := by
    intro i j hij
    refine (isDesign_rsDesign (k := 8 * t + 2) ((le_max_left _ _).trans hprime)).right _ _ ?_
    intro heq
    apply hij
    have hval := congrArg Fin.val ((Fintype.equivFin _).symm.injective heq)
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hval
    rw [Nat.mod_eq_of_lt (i.isLt.trans_le hle_prime),
      Nat.mod_eq_of_lt (j.isLt.trans_le hle_prime)] at hval
    exact Fin.ext hval
  refine isHittingSet_generatorHittingSet_of_border_hard hmul hdeg hS fun G hG hGΔ => ?_
  have hrc : SPFormula.rootCost (n ^ c * B) δ ≤ ν ^ (64 * t * c + 7) := by
    have hs : n ^ c * B + 1 ≤ (B + 1) * (2 ^ (8 * t * c) * ν ^ (8 * t * c)) := by
      have hnc : n ^ c ≤ 2 ^ (8 * t * c) * ν ^ (8 * t * c) :=
        (Nat.pow_le_pow_left hlt_n.le c).trans_eq (by rw [← pow_mul, mul_pow])
      have h1 : 1 ≤ n ^ c := Nat.one_le_pow _ _ hn1
      nlinarith only [hnc, h1]
    have hδν : δ + 1 ≤ ν :=
      Nat.succ_le_of_lt ((Nat.log_le_self 2 _).trans_lt (Nat.log_lt_self 2 (NeZero.ne _)))
    calc SPFormula.rootCost (n ^ c * B) δ
        = 2 ^ 36 * (n ^ c * B + 1) ^ 8 * (δ + 1) ^ 6 := rfl
      _ ≤ 2 ^ 36 * ((B + 1) * (2 ^ (8 * t * c) * ν ^ (8 * t * c))) ^ 8 * ν ^ 6 := by gcongr
      _ = 2 ^ 36 * (B + 1) ^ 8 * 2 ^ (64 * t * c) * ν ^ (64 * t * c + 6) := by ring
      _ ≤ ν * ν ^ (64 * t * c + 6) := by
          have hbig := (le_max_right _ _).trans hν_big; gcongr
      _ = ν ^ (64 * t * c + 7) := by ring
  refine hrc.trans_lt (hν₀ K hν_lb (immVarEquiv ν δ) G hGΔ ?_)
  change Approximates (rename (immVarEquiv ν δ) G.polynomial) (imm K ν δ)
  rw [← rename_polynomial_immFormula (K := K) ν, MvPolynomial.rename_eq_aeval,
    MvPolynomial.rename_eq_aeval]
  simpa only [map_X, Function.comp_def] using
    hG.aeval fun v => approximates_map_C (X (immVarEquiv ν δ v))

private theorem unfold_poly_le {n c Δ B : ℕ} (hn : 2 ≤ n) (hB : B ≤ n ^ c) {δ : ℕ}
    (hδ : δ ≤ Δ) : (B + n + 1) ^ (2 * δ + 1) ≤ n ^ ((c + 2) * (2 * Δ + 1)) := by
  have h1 : 1 ≤ n ^ c := Nat.one_le_pow _ _ (by omega)
  have hbase : B + n + 1 ≤ n ^ (c + 2) := by
    have hsq := Nat.mul_le_mul_left (n ^ c) (by nlinarith only [hn] : n + 2 ≤ n ^ 2)
    have hn_le := Nat.mul_le_mul_right n h1
    rw [pow_add]; nlinarith only [hB, h1, hsq, hn_le]
  rw [pow_mul]
  exact (Nat.pow_le_pow_left hbase _).trans
    (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) (by omega))

private theorem eventually_border_of_unfold (K : Type*) [Field K] [CharZero K] (Δ c t : ℕ)
    (ht : 1 ≤ t) (S : ∀ n, Set (MvPolynomial (Fin n) K))
    (hS : ∀ n ≥ 2, ∀ p ∈ S n, ∃ C : SPCircuit K⸨X⸩ n, Approximates C.polynomial p ∧
      C.productDepth ≤ Δ ∧ C.toSPFormula.nodeCount ≤ n ^ ((c + 2) * (2 * Δ + 1))) :
    ∀ᶠ n in atTop, IsHittingSet (constantDepthHittingSet K ((c + 2) * (2 * Δ + 1)) t n) (S n) := by
  filter_upwards [eventually_isHittingSet_constantDepthHittingSet_border K Δ
      ((c + 2) * (2 * Δ + 1)) t ht, eventually_ge_atTop 2] with n hH hn
  refine hH.mono subset_rfl fun p hp => ?_
  obtain ⟨C, happrox, hCΔ, hnode⟩ := hS n hn p hp
  exact ⟨C.toSPFormula, by rwa [SPCircuit.polynomial_toSPFormula],
    (SPCircuit.productDepth_toSPFormula_le C).trans hCΔ, hnode⟩

/-- **Unconditional subexponential hitting sets for unrestricted-pole-order border simple
constant-depth circuits** over every `[CharZero K]` field. -/
theorem eventually_isHittingSet_constantDepthHittingSet_border_circuit (K : Type*) [Field K]
    [CharZero K] (Δ c t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, IsHittingSet (constantDepthHittingSet K ((c + 2) * (2 * Δ + 1)) t n)
      {p | ∃ C : SPCircuit K⸨X⸩ n, C.IsSimple ∧ Approximates C.polynomial p ∧
        C.productDepth ≤ Δ ∧ C.size ≤ n ^ c} :=
  eventually_border_of_unfold K Δ c t ht _ fun _ hn _ ⟨C, hC, happrox, hCΔ, hs⟩ =>
    ⟨C, happrox, hCΔ, (SPCircuit.nodeCount_toSPFormula_le hC).trans (unfold_poly_le hn hs hCΔ)⟩

/-- **Unconditional subexponential hitting sets for unrestricted-pole-order border multigraph
constant-depth circuits** (`C.wireCount + C.size ≤ n ^ c`, no `SPCircuit.IsSimple` hypothesis) over
every `[CharZero K]` field. -/
theorem eventually_isHittingSet_constantDepthHittingSet_border_wireCount (K : Type*) [Field K]
    [CharZero K] (Δ c t : ℕ) (ht : 1 ≤ t) :
    ∀ᶠ n in atTop, IsHittingSet (constantDepthHittingSet K ((c + 2) * (2 * Δ + 1)) t n)
      {p | ∃ C : SPCircuit K⸨X⸩ n, Approximates C.polynomial p ∧
        C.productDepth ≤ Δ ∧ C.wireCount + C.size ≤ n ^ c} :=
  eventually_border_of_unfold K Δ c t ht _ fun _ hn _ ⟨C, happrox, hCΔ, hs⟩ =>
    ⟨C, happrox, hCΔ,
      (SPCircuit.nodeCount_toSPFormula_le_wireCount C).trans (unfold_poly_le hn hs hCΔ)⟩

private theorem border_rpow_wrap {K : Type*} [Field K] (c : ℕ) {ε : ℝ} (hε : 0 < ε)
    {P : ℕ → ℕ → Prop} (hP : ∀ t, 1 ≤ t → ∀ᶠ n in atTop, P t n) :
    ∀ᶠ n in atTop, P ⌈ε⁻¹⌉₊ n ∧
      ((constantDepthHittingSet K c ⌈ε⁻¹⌉₊ n).card : ℝ) ≤ 2 ^ ((n : ℝ) ^ ε) := by
  have hpos : (0 : ℝ) < ⌈ε⁻¹⌉₊ := (inv_pos.mpr hε).trans_le (Nat.le_ceil _)
  have ht : 1 ≤ ⌈ε⁻¹⌉₊ := by exact_mod_cast hpos
  have htε : 1 / (⌈ε⁻¹⌉₊ : ℝ) ≤ ε := by
    rw [one_div, inv_le_comm₀ hpos hε]; exact Nat.le_ceil _
  filter_upwards [hP _ ht, eventually_card_constantDepthHittingSet_le K c _ ht,
    eventually_ge_atTop 1] with n hp hc hn
  exact ⟨hp, hc.trans (Real.rpow_le_rpow_of_exponent_le one_le_two
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) htε))⟩

/-- **Unconditional `2^{n^ε}` black-box PIT for unrestricted-pole-order border constant-depth
formulas** over every `[CharZero K]` field. -/
theorem eventually_isHittingSet_constantDepthHittingSet_border_rpow (K : Type*) [Field K]
    [CharZero K] (Δ c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      IsHittingSet (constantDepthHittingSet K c ⌈ε⁻¹⌉₊ n)
        {p | ∃ F : SPFormula K⸨X⸩ n, Approximates F.polynomial p ∧
          F.productDepth ≤ Δ ∧ F.nodeCount ≤ n ^ c} ∧
      ((constantDepthHittingSet K c ⌈ε⁻¹⌉₊ n).card : ℝ) ≤ 2 ^ ((n : ℝ) ^ ε) :=
  border_rpow_wrap c hε (fun t ht =>
    eventually_isHittingSet_constantDepthHittingSet_border K Δ c t ht)

/-- **Unconditional `2^{n^ε}` black-box PIT for unrestricted-pole-order border simple
constant-depth circuits** over every `[CharZero K]` field. -/
theorem eventually_isHittingSet_constantDepthHittingSet_border_circuit_rpow (K : Type*) [Field K]
    [CharZero K] (Δ c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      IsHittingSet (constantDepthHittingSet K ((c + 2) * (2 * Δ + 1)) ⌈ε⁻¹⌉₊ n)
        {p | ∃ C : SPCircuit K⸨X⸩ n, C.IsSimple ∧ Approximates C.polynomial p ∧
          C.productDepth ≤ Δ ∧ C.size ≤ n ^ c} ∧
      ((constantDepthHittingSet K ((c + 2) * (2 * Δ + 1)) ⌈ε⁻¹⌉₊ n).card : ℝ) ≤
        2 ^ ((n : ℝ) ^ ε) :=
  border_rpow_wrap ((c + 2) * (2 * Δ + 1)) hε (fun t ht =>
    eventually_isHittingSet_constantDepthHittingSet_border_circuit K Δ c t ht)

/-- **Unconditional `2^{n^ε}` black-box PIT for unrestricted-pole-order border multigraph
constant-depth circuits** (`C.wireCount + C.size ≤ n ^ c`) over every `[CharZero K]` field. -/
theorem eventually_isHittingSet_constantDepthHittingSet_border_wireCount_rpow (K : Type*) [Field K]
    [CharZero K] (Δ c : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      IsHittingSet (constantDepthHittingSet K ((c + 2) * (2 * Δ + 1)) ⌈ε⁻¹⌉₊ n)
        {p | ∃ C : SPCircuit K⸨X⸩ n, Approximates C.polynomial p ∧
          C.productDepth ≤ Δ ∧ C.wireCount + C.size ≤ n ^ c} ∧
      ((constantDepthHittingSet K ((c + 2) * (2 * Δ + 1)) ⌈ε⁻¹⌉₊ n).card : ℝ) ≤
        2 ^ ((n : ℝ) ^ ε) :=
  border_rpow_wrap ((c + 2) * (2 * Δ + 1)) hε (fun t ht =>
    eventually_isHittingSet_constantDepthHittingSet_border_wireCount K Δ c t ht)

end Cslib.Circuits.Arithmetic
