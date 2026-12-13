/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BerlekampWelch
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.DivMod
public import CslibFrontier.Foundations.LinearAlgebra.LinearSolve

/-!
# Computable Berlekamp–Welch Decoder via Linear Elimination and Coefficient-List Division

Refines the noncomputable decoder `Cslib.Code.berlekampWelch` in
`CslibFrontier.Foundations.Data.Code.BerlekampWelch` with an executable, `Classical.choose`-free
implementation over any `[Field F] [DecidableEq F]` for `Fin n`-indexed evaluation points:

1. **Key-equation solver**: forms the `n × (2 * e + k + 1)` linear system `keyMatrix`
   for `w i * E (α i) - Q (α i) = 0` and extracts a monic degree-`e` error locator directly using
   `Cslib.LinearAlgebra.kernelVecAt` pinned at the `X ^ e` coordinate (`⟨e, _⟩`).
2. **Computable polynomial division**: divides little-endian coefficient lists via
   `Polynomial.CoeffList.div` and `Polynomial.CoeffList.mod` from
   `CslibFrontier.Foundations.Data.Polynomial.CoeffList.DivMod`.
3. **Executable refinement**: `berlekampWelchCoeffs` returns the canonical trimmed little-endian
   coefficient list (`Polynomial.CoeffList.IsTrimmed`) of the decoded polynomial,
   `berlekampWelchEval` evaluates it via Horner's rule (`Polynomial.evalCoeffList`), and
   `map_ofCoeffList_berlekampWelchCoeffs` proves exact equality with `Cslib.Code.berlekampWelch`
   whenever `α` is injective and `2 * e + k ≤ n`.

No running time is formalized here; every operation is structurally recursive and kernel-reducible.

## Main definitions

* `Cslib.Code.berlekampWelchCoeffs`: computable decoder returning a trimmed little-endian
  coefficient list (`Option (List F)`).
* `Cslib.Code.berlekampWelchEval`: computable codeword decoder (`Option (Fin n → F)`).

## Main results

* `Cslib.Code.berlekampWelchCoeffs_spec`: soundness, trimming, and length bound (`≤ k`) of
  `berlekampWelchCoeffs` for arbitrary received words.
* `Cslib.Code.berlekampWelchCoeffs_eq_some`: unique-decoding completeness of
  `berlekampWelchCoeffs`.
* `Cslib.Code.map_ofCoeffList_berlekampWelchCoeffs`: exact refinement
  `(berlekampWelchCoeffs α e k w).map Polynomial.ofCoeffList = berlekampWelch α e k w` for
  injective `α` with `2 * e + k ≤ n`.
* `Cslib.Code.berlekampWelchEval_mem_reedSolomon`,
  `Cslib.Code.berlekampWelchEval_eq_some_of_mem_reedSolomon`: soundness and unique-decoding
  completeness of `berlekampWelchEval`.

## References

* [L. R. Welch and E. R. Berlekamp,
  *Error correction for algebraic block codes*][WelchBerlekamp1986],
  US Patent 4,633,470, 1986 (locator not verified).
* [V. Guruswami, A. Rudra, and M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019]
  (locator not verified).
-/

public section

namespace Cslib.Code

open Finset Polynomial Cslib.LinearAlgebra
open scoped Matrix

namespace BerlekampWelch

variable {F : Type*} [Field F]

private theorem ofCoeffList_ofFn_eq_sum {d : ℕ} (c : Fin d → F) :
    ofCoeffList (List.ofFn c) = ∑ j : Fin d, C (c j) * X ^ j.val := by
  induction d with
  | zero => simp only [List.ofFn_zero, ofCoeffList_nil, Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    rw [List.ofFn_succ, ofCoeffList_cons, ih (fun j => c j.succ), Fin.sum_univ_succ,
      Finset.mul_sum, Fin.val_zero, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, pow_succ', mul_left_comm]

private theorem degree_ofCoeffList_lt_length (l : List F) :
    (ofCoeffList l).degree < (l.length : WithBot ℕ) := by
  rcases eq_or_ne (ofCoeffList l) 0 with h0 | hne
  · rw [h0, degree_zero]
    exact WithBot.bot_lt_coe _
  · have hl : 0 < l.length := by
      cases l with
      | nil => exact absurd ofCoeffList_nil hne
      | cons _ _ => exact Nat.succ_pos _
    rw [degree_eq_natDegree hne]
    exact WithBot.coe_lt_coe.mpr ((natDegree_ofCoeffList_le l).trans_lt (Nat.sub_lt hl Nat.one_pos))

private def keyMatrix {n : ℕ} (α w : Fin n → F) (e k : ℕ) :
    Matrix (Fin n) (Fin (2 * e + k + 1)) F :=
  fun i col =>
    if col.val < e + 1 then w i * α i ^ col.val else -(α i ^ (col.val - (e + 1)))

private theorem mulVec_keyMatrix_eq {n e k : ℕ} (α w : Fin n → F)
    (v : Fin (2 * e + k + 1) → F) (i : Fin n) :
    let E := ofCoeffList (List.ofFn fun j : Fin (e + 1) => v ⟨j.val, by omega⟩)
    let Q := ofCoeffList (List.ofFn fun j : Fin (e + k) => v ⟨e + 1 + j.val, by omega⟩)
    (keyMatrix α w e k *ᵥ v) i = w i * E.eval (α i) - Q.eval (α i) := by
  dsimp only
  rw [ofCoeffList_ofFn_eq_sum, ofCoeffList_ofFn_eq_sum, Matrix.mulVec, dotProduct]
  have heq : (e + 1) + (e + k) = 2 * e + k + 1 := by omega
  rw [← Fintype.sum_equiv (finCongr heq)
      (fun j => keyMatrix α w e k i (finCongr heq j) * v (finCongr heq j))
      (fun l => keyMatrix α w e k i l * v l) (fun _ => rfl), Fin.sum_univ_add]
  have heval {d : ℕ} (f : Fin d → F) :
      (∑ j : Fin d, C (f j) * X ^ j.val).eval (α i) = ∑ j : Fin d, f j * α i ^ j.val := by
    change evalRingHom (α i) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  rw [heval, heval, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [keyMatrix, finCongr_apply, Fin.val_cast, Fin.val_castAdd, j.isLt, ↓reduceIte]
    have hidx : (Fin.cast heq (Fin.castAdd (e + k) j)) = ⟨j.val, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd])
    rw [hidx, mul_assoc, mul_comm (α i ^ j.val)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [keyMatrix, finCongr_apply, Fin.val_cast, Fin.val_natAdd,
      show ¬ e + 1 + j.val < e + 1 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    have hidx : (Fin.cast heq (Fin.natAdd (e + 1) j)) = ⟨e + 1 + j.val, by omega⟩ :=
      Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd])
    rw [hidx, neg_mul, mul_comm]

private theorem exists_keyMatrix_kernel_of_isSolution {n e k : ℕ} {α w : Fin n → F}
    {E Q : F[X]} (hSol : IsSolution α w e k E Q) :
    ∃ u : Fin (2 * e + k + 1) → F, keyMatrix α w e k *ᵥ u = 0 ∧ u ⟨e, by omega⟩ ≠ 0 := by
  let u : Fin (2 * e + k + 1) → F := fun col =>
    if col.val < e + 1 then E.coeff col.val else Q.coeff (col.val - (e + 1))
  have hEu : ofCoeffList (List.ofFn fun j : Fin (e + 1) => u ⟨j.val, by omega⟩) = E := by
    rw [ofCoeffList_ofFn_eq_sum]
    conv_rhs => rw [as_sum_range' E (e + 1) (Nat.lt_succ_of_le hSol.natDegree_eq.le)]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u, j.isLt, ↓reduceIte, C_mul_X_pow_eq_monomial]
  have hQu : ofCoeffList (List.ofFn fun j : Fin (e + k) => u ⟨e + 1 + j.val, by omega⟩) = Q := by
    rw [ofCoeffList_ofFn_eq_sum]
    rcases eq_or_ne Q 0 with rfl | hQ0
    · exact Finset.sum_eq_zero fun j _ => by
        simp only [u, show ¬ e + 1 + j.val < e + 1 by omega, ↓reduceIte, coeff_zero, map_zero,
          zero_mul]
    · conv_rhs => rw [as_sum_range' Q (e + k) ((natDegree_lt_iff_degree_lt hQ0).mpr hSol.degree_lt)]
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [u, show ¬ e + 1 + j.val < e + 1 by omega, ↓reduceIte, Nat.add_sub_cancel_left,
        C_mul_X_pow_eq_monomial]
  refine ⟨u, funext fun i => ?_, ?_⟩
  · rw [mulVec_keyMatrix_eq, hEu, hQu, hSol.eval_eq i, sub_self, Pi.zero_apply]
  · change (if e < e + 1 then E.coeff e else Q.coeff (e - (e + 1))) ≠ 0
    rw [ite_eq_left_iff.mpr (by omega), ← hSol.natDegree_eq, ← leadingCoeff,
      hSol.monic.leadingCoeff]
    exact one_ne_zero

private theorem monic_ofCoeffList_ofFn_last_one {e : ℕ} (c : Fin (e + 1) → F)
    (hlast : c ⟨e, Nat.lt_succ_self e⟩ = 1) :
    (ofCoeffList (List.ofFn c)).Monic ∧ (ofCoeffList (List.ofFn c)).natDegree = e := by
  have happ : List.ofFn c = (List.ofFn fun j : Fin e => c j.castSucc) ++ [1] := by
    rw [List.ofFn_succ_last, Fin.last, hlast]
  have htrim : CoeffList.IsTrimmed (List.ofFn c) :=
    happ ▸ CoeffList.isTrimmed_append_singleton _ one_ne_zero
  have hne : List.ofFn c ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_ofFn]; exact Nat.succ_pos e)
  refine ⟨?_, by simpa only [List.length_ofFn, Nat.add_sub_cancel] using
    htrim.natDegree_ofCoeffList hne⟩
  rw [Monic, htrim.leadingCoeff_ofCoeffList, happ, List.getLastD_concat]

end BerlekampWelch

open BerlekampWelch

/-- **Computable Berlekamp–Welch decoder** returning the canonical trimmed little-endian
coefficient list of the decoded polynomial of degree `< k`, using
`Cslib.LinearAlgebra.kernelVecAt` pinned at the monic `X ^ e` coordinate and
`Polynomial.CoeffList.div` / `Polynomial.CoeffList.mod`. -/
def berlekampWelchCoeffs {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (e k : ℕ) (w : Fin n → F) : Option (List F) :=
  let v := kernelVecAt (keyMatrix α w e k) ⟨e, by omega⟩
  if v ⟨e, by omega⟩ = 1 then
    let eList := List.ofFn fun j : Fin (e + 1) => v ⟨j.val, by omega⟩
    let qList := List.ofFn fun j : Fin (e + k) => v ⟨e + 1 + j.val, by omega⟩
    let q := CoeffList.div qList eList
    if CoeffList.mod qList eList = [] ∧ q.length ≤ k ∧
        (Finset.univ.filter fun i : Fin n => evalCoeffList (α i) q ≠ w i).card ≤ e then
      some q
    else
      none
  else
    none

/-- **Computable Berlekamp–Welch codeword decoder** evaluating `berlekampWelchCoeffs` at `α` via
Horner's rule (`Polynomial.evalCoeffList`). -/
@[expose] def berlekampWelchEval {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin n → F) (e k : ℕ) (w : Fin n → F) : Option (Fin n → F) :=
  (berlekampWelchCoeffs α e k w).map fun q i => evalCoeffList (α i) q

/-- **Soundness of `berlekampWelchCoeffs`**: for every received word `w`, any returned coefficient
list `q` is trimmed, has length `≤ k`, denotes a polynomial of degree `< k`, and evaluates within
Hamming distance `e` of `w`. -/
theorem berlekampWelchCoeffs_spec {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α w : Fin n → F} {e k : ℕ} {q : List F} (hq : berlekampWelchCoeffs α e k w = some q) :
    CoeffList.IsTrimmed q ∧ q.length ≤ k ∧ (ofCoeffList q).degree < k ∧
      hammingDist (fun i => (ofCoeffList q).eval (α i)) w ≤ e := by
  dsimp only [berlekampWelchCoeffs] at hq
  split_ifs at hq with hv hchk
  obtain rfl := Option.some.inj hq
  exact ⟨CoeffList.isTrimmed_div _ _, hchk.2.1,
    (degree_ofCoeffList_lt_length _).trans_le (WithBot.coe_le_coe.mpr hchk.2.1),
    by simpa only [hammingDist, eval_ofCoeffList] using hchk.2.2⟩

/-- **Completeness of `berlekampWelchCoeffs`**: when `α` is injective and `2 * e + k ≤ n`, every
polynomial `p` of degree `< k` within Hamming distance `e` of `w` is recovered by
`berlekampWelchCoeffs α e k w`. -/
theorem berlekampWelchCoeffs_eq_some {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α w : Fin n → F} (hα : Function.Injective α) {e k : ℕ} (hn : 2 * e + k ≤ n)
    {p : F[X]} (hp : p.degree < k) (he : hammingDist (fun i => p.eval (α i)) w ≤ e) :
    ∃ q : List F, berlekampWelchCoeffs α e k w = some q ∧ ofCoeffList q = p := by
  obtain ⟨E₀, Q₀, hSol₀⟩ := exists_isSolution hp he
  set v := kernelVecAt (keyMatrix α w e k) ⟨e, by omega⟩
  have hv1 : v ⟨e, by omega⟩ = 1 :=
    (kernelVecAt_apply_self_eq_one_iff _ _).mpr (exists_keyMatrix_kernel_of_isSolution hSol₀)
  set eList := List.ofFn fun j : Fin (e + 1) => v ⟨j.val, by omega⟩
  set qList := List.ofFn fun j : Fin (e + k) => v ⟨e + 1 + j.val, by omega⟩
  obtain ⟨hE_monic, hE_nat⟩ := monic_ofCoeffList_ofFn_last_one
    (fun j : Fin (e + 1) => v ⟨j.val, by omega⟩) hv1
  have hSol : IsSolution α w e k (ofCoeffList eList) (ofCoeffList qList) :=
    { monic := hE_monic
      natDegree_eq := hE_nat
      degree_lt := by
        simpa only [qList, List.length_ofFn] using degree_ofCoeffList_lt_length qList
      eval_eq := fun i => by
        have hk := congrFun (mulVec_kernelVecAt (keyMatrix α w e k) ⟨e, by omega⟩) i
        rw [mulVec_keyMatrix_eq, Pi.zero_apply, sub_eq_zero] at hk
        exact hk.symm }
  have hQpE : ofCoeffList qList = p * ofCoeffList eList :=
    hSol.eq_mul hα (by simpa only [Fintype.card_fin] using hn) hp he
  have hdvd : ofCoeffList eList ∣ ofCoeffList qList := ⟨p, by rw [hQpE, mul_comm]⟩
  have hr_nil : CoeffList.mod qList eList = [] :=
    (CoeffList.mod_eq_nil_iff_dvd qList eList).mpr hdvd
  have hq_eq : ofCoeffList (CoeffList.div qList eList) = p :=
    mul_right_cancel₀ hE_monic.ne_zero ((CoeffList.ofCoeffList_div_mul_of_dvd hdvd).trans hQpE)
  have hq_len : (CoeffList.div qList eList).length ≤ k := by
    rw [← CoeffList.trim_div qList eList]
    exact CoeffList.length_trim_le_of_coeff_eq_zero fun m hm => by
      rw [hq_eq]
      exact coeff_eq_zero_of_degree_lt (hp.trans_le (WithBot.coe_le_coe.mpr hm))
  have hdist :
      (Finset.univ.filter fun i : Fin n =>
        evalCoeffList (α i) (CoeffList.div qList eList) ≠ w i).card ≤ e := by
    simpa only [hammingDist, ← eval_ofCoeffList, hq_eq] using he
  refine ⟨CoeffList.div qList eList, ?_, hq_eq⟩
  dsimp only [berlekampWelchCoeffs]
  rw [ite_eq_left_iff.mpr fun h => absurd hv1 h,
    ite_eq_left_iff.mpr fun h => absurd ⟨hr_nil, hq_len, hdist⟩ h]

/-- **Exact refinement of `Cslib.Code.berlekampWelch`**: for injective `α` with `2 * e + k ≤ n`,
the executable decoder `berlekampWelchCoeffs` agrees with `Cslib.Code.berlekampWelch` under
`Polynomial.ofCoeffList`. -/
theorem map_ofCoeffList_berlekampWelchCoeffs {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α w : Fin n → F} (hα : Function.Injective α) {e k : ℕ} (hn : 2 * e + k ≤ n) :
    (berlekampWelchCoeffs α e k w).map ofCoeffList = berlekampWelch α e k w := by
  have hn' : 2 * e + k ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
  cases hbw : berlekampWelch α e k w with
  | some p =>
    obtain ⟨q, hq, rfl⟩ := berlekampWelchCoeffs_eq_some hα hn
      (degree_lt_of_berlekampWelch_eq_some hbw) (hammingDist_le_of_berlekampWelch_eq_some hbw)
    rw [hq, Option.map_some]
  | none =>
    cases hco : berlekampWelchCoeffs α e k w with
    | none => rfl
    | some q =>
      obtain ⟨_, _, hdeg, hdist⟩ := berlekampWelchCoeffs_spec hco
      have hsome := berlekampWelch_eq_some hα hn' hdeg hdist
      rw [hbw] at hsome
      cases hsome

/-- Every codeword emitted by `berlekampWelchEval` lies in `reedSolomon α k` and is within
Hamming distance `e` of `w`. -/
theorem berlekampWelchEval_mem_reedSolomon {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {α w : Fin n → F} {e k : ℕ} {c : Fin n → F} (hc : berlekampWelchEval α e k w = some c) :
    c ∈ reedSolomon α k ∧ hammingDist w c ≤ e := by
  dsimp only [berlekampWelchEval] at hc
  cases hq : berlekampWelchCoeffs α e k w with
  | none =>
    rw [hq] at hc
    cases hc
  | some q =>
    rw [hq, Option.map_some, Option.some.injEq] at hc
    obtain ⟨_, _, hdeg, hdist⟩ := berlekampWelchCoeffs_spec hq
    have hceq : c = fun i => (ofCoeffList q).eval (α i) := by
      rw [← hc]
      exact funext fun i => (eval_ofCoeffList (α i) q).symm
    rw [hceq, hammingDist_comm]
    exact ⟨eval_mem_reedSolomon α hdeg, hdist⟩

/-- Unique-decoding completeness of `berlekampWelchEval`: whenever `α` is injective,
`2 * e + k ≤ n`, `c ∈ reedSolomon α k`, and `hammingDist w c ≤ e`,
`berlekampWelchEval α e k w = some c`. -/
theorem berlekampWelchEval_eq_some_of_mem_reedSolomon {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {α w c : Fin n → F} (hα : Function.Injective α) {e k : ℕ} (hn : 2 * e + k ≤ n)
    (hc : c ∈ reedSolomon α k) (hd : hammingDist w c ≤ e) :
    berlekampWelchEval α e k w = some c := by
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.mp hc
  rw [hammingDist_comm] at hd
  obtain ⟨q, hq, hqp⟩ := berlekampWelchCoeffs_eq_some hα hn hp hd
  rw [berlekampWelchEval, hq, Option.map_some]
  congr 1
  funext i
  rw [← eval_ofCoeffList, hqp]

end Cslib.Code
