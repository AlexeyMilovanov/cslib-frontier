/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.LinearHash
public import CslibFrontier.Computability.Probabilistic.Sampling.FisherYates
public import CslibFrontier.Foundations.Data.BitString.List.ZModTwo
public import CslibFrontier.Foundations.Data.Matrix.Binary
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ZModLinAlg.Augmented
import CslibFrontier.Foundations.Data.Code.ParityCheck
import CslibFrontier.Tactic.RealizePPT

/-!
# Polynomial-Time Word-Level Linear Algebra over `𝔽₂`

Executable word-level (`List Bool`) matrix and vector operations over `ZMod 2`, exact bridges to
Mathlib `Matrix (Fin r) (Fin c) (ZMod 2)` via `Cslib.Matrix.toBinary` / `Cslib.Matrix.ofBinary`
(with bit width `1`), and uniform polynomial-time Turing machine certificates
(`Turing.MultiTapeTM.ComputableInPolyTime`).

Reusing the pivot-basis engine `Cslib.Complexity.ZModLinAlg` on column-augmented length-`(r + c)`
vectors `[col_j(A) | e_j]`, this module computes in polynomial time:
* full-rank / invertibility predicates (`isFullRankBits`),
* dual / kernel-basis matrices (`dualMatrixBits`: full-rank `(c - r) × c` matrix `D` with
  `A * Dᵀ = 0` when `A` has rank `r`),
* syndrome preimages (`preimageBits`: `c₀` with `A *ᵥ c₀ = s`), and
* right inverses (`rightInverseBits`: `R` with `A * R = 1`).

## Main definitions

* `Cslib.Crypto.Protocols.McEliece.matFromBits`, `Cslib.Crypto.Protocols.McEliece.matToBits`:
  conversions between row-major `List Bool` words and matrices over `ZMod 2` (paired with
  `Cslib.BitString.bitsToZMod` / `Cslib.BitString.zmodToBits` for vectors).
* `Cslib.Crypto.Protocols.McEliece.vecXorBits`,
  `Cslib.Crypto.Protocols.McEliece.vecMatBits`,
  `Cslib.Crypto.Protocols.McEliece.permMatBits`: polynomial-time word-level vector, matrix, and
  permutation operations (binary matrix multiplication reuses `Cslib.Matrix.mulBinary _ _ _ 1`).
* `Cslib.Crypto.Protocols.McEliece.isFullRankBits`: full-row-rank decision procedure over `ZMod 2`.
* `Cslib.Crypto.Protocols.McEliece.dualMatrixBits`: `(c - r) × c` dual matrix computation.
* `Cslib.Crypto.Protocols.McEliece.preimageBits`: linear-system preimage computation.
* `Cslib.Crypto.Protocols.McEliece.rightInverseBits`: `c × r` right-inverse computation.

## Main results

* `Cslib.Crypto.Protocols.McEliece.wordHash_eq`,
  `Cslib.Crypto.Protocols.McEliece.vecMatBits_eq`,
  `Cslib.Crypto.Protocols.McEliece.matFromBits_permMatBits`: exact algebraic bridges to `Matrix`.
* `Cslib.Crypto.Protocols.McEliece.isFullRankBits_eq_true_iff`,
  `Cslib.Crypto.Protocols.McEliece.dualMatrixBits_spec`,
  `Cslib.Crypto.Protocols.McEliece.preimageBits_spec`,
  `Cslib.Crypto.Protocols.McEliece.rightInverseBits_spec`: exact correctness specifications.
* `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_isFullRankBits`,
  `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_dualMatrixBits`,
  `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_preimageBits`,
  `Cslib.Crypto.Protocols.McEliece.computableInPolyTime_rightInverseBits`: uniform polynomial-time
  Turing machine certificates.
-/

public section

namespace Cslib.Crypto.Protocols.McEliece

open _root_.Matrix BitString Turing.MultiTapeTM Cslib.Complexity.ZModLinAlg

/-! ### Bit-string matrix & vector conversions over `ZMod 2` -/

/-- Read a row-major flat bit list of `r * c` bits into a matrix over `ZMod 2`. -/
@[expose] def matFromBits (r c : ℕ) (w : List Bool) : Matrix (Fin r) (Fin c) (ZMod 2) :=
  Cslib.Matrix.ofBinary r c 1 w

/-- Encode a matrix over `ZMod 2` into its row-major flat bit list of length `r * c`. -/
@[expose] def matToBits {r c : ℕ} (A : Matrix (Fin r) (Fin c) (ZMod 2)) : List Bool :=
  Cslib.Matrix.toBinary (rows := r) (cols := c) (w := 1) A

@[simp] theorem length_matToBits {r c : ℕ} (A : Matrix (Fin r) (Fin c) (ZMod 2)) :
    (matToBits A).length = r * c := by
  simp [matToBits]

private theorem matFromBits_apply (r c : ℕ) (w : List Bool) (i : Fin r) (j : Fin c) :
    matFromBits r c w i j = bitEquiv.symm (w.getD (i.val * c + j.val) false) := by
  rw [matFromBits, Cslib.Matrix.ofBinary_apply, Cslib.Matrix.binaryEntry]
  have h1 : listRow 1 (i.val * c + j.val) w = [w.getD (i.val * c + j.val) false] := by
    rw [listRow, Nat.mul_one]
    by_cases h : i.val * c + j.val < w.length
    · rw [List.getD, List.getElem?_eq_getElem h, Option.getD_some,
        List.drop_eq_getElem_cons h]
      rfl
    · have hle : w.length ≤ i.val * c + j.val := Nat.le_of_not_lt h
      rw [List.getD, List.getElem?_eq_none hle, Option.getD_none, List.drop_eq_nil_of_le hle]
      rfl
  rw [h1]
  cases w.getD (i.val * c + j.val) false <;> rfl

@[simp] theorem matFromBits_matToBits {r c : ℕ} (A : Matrix (Fin r) (Fin c) (ZMod 2)) :
    matFromBits r c (matToBits A) = A := by
  simpa only [matFromBits, matToBits] using
    Cslib.Matrix.ofBinary_toBinary (rows := r) (cols := c) (w := 1) A

theorem matToBits_matFromBits {r c : ℕ} {w : List Bool} (hw : w.length = r * c) :
    matToBits (matFromBits r c w) = w := by
  simpa only [matFromBits, matToBits] using
    Cslib.Matrix.toBinary_ofBinary (rows := r) (cols := c) (w := 1) (by simpa using hw)

/-! ### Word-level XOR, matrix-vector, matrix-matrix, and permutation operations -/

/-- Pointwise XOR of two bit lists (stopping at the shorter length). -/
def vecXorBits (u v : List Bool) : List Bool :=
  u.zipWith Bool.xor v

@[simp] theorem length_vecXorBits (u v : List Bool) :
    (vecXorBits u v).length = min u.length v.length := by
  simp [vecXorBits]

theorem bitsToZMod_vecXorBits {n : ℕ} {u v : List Bool} (hu : u.length = n) (hv : v.length = n) :
    bitsToZMod n (vecXorBits u v) = bitsToZMod n u + bitsToZMod n v := by
  ext i
  have hiu : i.val < u.length := hu ▸ i.isLt
  have hiv : i.val < v.length := hv ▸ i.isLt
  simp only [vecXorBits, bitsToZMod, Pi.add_apply, List.getD]
  rw [List.getElem?_eq_getElem (by simpa [List.length_zipWith] using Nat.lt_min.mpr ⟨hiu, hiv⟩),
    List.getElem_zipWith, List.getElem?_eq_getElem hiu, List.getElem?_eq_getElem hiv]
  simp only [Option.getD_some]
  cases u[i.val] <;> cases v[i.val] <;> rfl

theorem wordHash_eq {r c : ℕ} {Mbits vbits : List Bool} (hv : vbits.length = c) :
    Cslib.BitString.LinearHash.wordHash r Mbits vbits =
      zmodToBits (Matrix.mulVec (matFromBits r c Mbits) (bitsToZMod c vbits)) := by
  unfold Cslib.BitString.LinearHash.wordHash listRows
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map, List.length_range] at hi
  rw [List.getElem_map, List.getElem_map, List.getElem_range]
  simp only [zmodToBits, List.getElem_ofFn, Matrix.mulVec, dotProduct]
  have hrow : listRow c i Mbits =
      List.ofFn fun j : Fin c => bitEquiv (matFromBits r c Mbits ⟨i, hi⟩ j) := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    rw [List.getElem_ofFn, matFromBits_apply, bitEquiv.apply_symm_apply,
      ← getD_listRow (by simpa using hj), List.getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hv_eq : vbits = List.ofFn fun j : Fin c => bitEquiv (bitsToZMod c vbits j) := by
    refine List.ext_getElem (by simpa using hv) fun j hj _ => ?_
    rw [List.getElem_ofFn, bitsToZMod, bitEquiv.apply_symm_apply, List.getD,
      List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hv, hrow]
  conv_lhs => rw [hv_eq]
  rw [listDot_ofFn]
  simp only [dotProduct, map_sum, map_mul]

/-- Transpose an `r × c` row-major matrix word into a `c × r` row-major word. -/
private def transposeBits (r c : ℕ) (Mbits : List Bool) : List Bool :=
  (List.range c).flatMap fun j => (List.range r).map fun i => Mbits.getD (i * c + j) false

@[simp] private theorem length_transposeBits (r c : ℕ) (Mbits : List Bool) :
    (transposeBits r c Mbits).length = c * r := by
  simp [transposeBits, List.length_flatMap, List.map_const', List.sum_replicate]

private theorem getD_transposeBits {r c : ℕ} (Mbits : List Bool) {j i : ℕ} (hj : j < c)
    (hi : i < r) :
    (transposeBits r c Mbits).getD (j * r + i) false = Mbits.getD (i * c + j) false := by
  have hrow : listRow r j (transposeBits r c Mbits) =
      (List.range r).map fun i => Mbits.getD (i * c + j) false := by
    have := listRow_flatMap_append (α := ℕ) (width := r)
      (fun j => (List.range r).map fun i => Mbits.getD (i * c + j) false)
      (List.range c) (fun _ _ => by simp) [] j (by simpa using hj)
    simpa [transposeBits, hj] using this
  have hget := getD_listRow (width := r) (row := j) (i := i) (word := transposeBits r c Mbits) hi
  rw [hrow, List.getD, List.getElem?_eq_getElem (by simpa using hi), Option.getD_some,
    List.getElem_map, List.getElem_range] at hget
  exact hget.symm

private theorem matFromBits_transposeBits (r c : ℕ) (Mbits : List Bool) :
    matFromBits c r (transposeBits r c Mbits) = (matFromBits r c Mbits).transpose := by
  ext j i
  rw [Matrix.transpose_apply, matFromBits_apply, matFromBits_apply,
    getD_transposeBits Mbits j.isLt i.isLt]

/-- Row-vector matrix product `m ᵥ* G` on words. -/
def vecMatBits (r c : ℕ) (Gbits mbits : List Bool) : List Bool :=
  Cslib.BitString.LinearHash.wordHash c (transposeBits r c Gbits) mbits

@[simp] theorem length_vecMatBits (r c : ℕ) (Gbits mbits : List Bool) :
    (vecMatBits r c Gbits mbits).length = c :=
  Cslib.BitString.LinearHash.length_wordHash c _ mbits

theorem vecMatBits_eq {r c : ℕ} {Gbits mbits : List Bool} (hm : mbits.length = r) :
    vecMatBits r c Gbits mbits =
      zmodToBits (Matrix.vecMul (bitsToZMod r mbits) (matFromBits r c Gbits)) := by
  rw [vecMatBits, wordHash_eq (c := r) hm, matFromBits_transposeBits, Matrix.mulVec_transpose]

/-- Row-major bit matrix of a permutation list `perm` (where `perm[i] = π(i)`), matching
`Matrix.permMatrix`. -/
def permMatBits (n : ℕ) (perm : List ℕ) : List Bool :=
  (List.range n).flatMap fun i => (List.range n).map fun j => decide (perm.getD i 0 == j)

@[simp] theorem length_permMatBits (n : ℕ) (perm : List ℕ) :
    (permMatBits n perm).length = n * n := by
  simp [permMatBits, List.length_flatMap, List.map_const', List.sum_replicate]

theorem matFromBits_permMatBits {n : ℕ} (P : Equiv.Perm (Fin n)) :
    matFromBits n n (permMatBits n (Probability.permOfEquiv P)) = P.permMatrix (ZMod 2) := by
  ext i j
  have hrow : listRow n i.val (permMatBits n (Probability.permOfEquiv P)) =
      (List.range n).map fun l => decide ((Probability.permOfEquiv P).getD i.val 0 == l) := by
    have h := listRow_flatMap_append (α := ℕ) (width := n)
      (fun k => (List.range n).map fun l => decide ((Probability.permOfEquiv P).getD k 0 == l))
      (List.range n) (fun _ _ => by simp) [] i.val (by simp [i.isLt])
    unfold permMatBits
    simp only [List.append_nil, List.getElem_range] at h
    exact h
  have hget : (permMatBits n (Probability.permOfEquiv P)).getD (i.val * n + j.val) false =
      decide ((P i).val == j.val) := by
    rw [← getD_listRow j.isLt, hrow, List.getD,
      List.getElem?_eq_getElem (by simp [j.isLt]), Option.getD_some,
      List.getElem_map, List.getElem_range]
    unfold Probability.permOfEquiv
    rw [List.getD, List.getElem?_eq_getElem (by simp [i.isLt]), Option.getD_some,
      List.getElem_ofFn]
  rw [matFromBits_apply, hget, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  by_cases h : P i = j
  · subst h; simp [Option.mem_def, Equiv.toPEquiv_apply, bitEquiv_symm_true]
  · have hne : (P i).val ≠ j.val := fun hval => h (Fin.ext hval)
    simp [Option.mem_def, Equiv.toPEquiv_apply, h, hne, bitEquiv_symm_false]

/-! ### `ZModLinAlg` column-augmented engine (`dualMatrixBits`, `preimageBits`, `rightInverseBits`)
-/

private def natToBool (x : ℕ) : Bool := decide (x % 2 = 1)

private def bitsToZModVec (v : List Bool) : List ℕ :=
  v.map Bool.toNat

private def zmodVecToBits (v : List ℕ) : List Bool :=
  v.map natToBool

@[simp] private theorem length_bitsToZModVec (v : List Bool) :
    (bitsToZModVec v).length = v.length := by
  simp [bitsToZModVec]

@[simp] private theorem length_zmodVecToBits (v : List ℕ) :
    (zmodVecToBits v).length = v.length := by
  simp [zmodVecToBits]

private theorem toZModVec_bitsToZModVec (n : ℕ) (v : List Bool) :
    toZModVec 2 n (bitsToZModVec v) = bitsToZMod n v := by
  ext i
  simp only [toZModVec_apply, bitsToZMod, bitsToZModVec]
  by_cases hi : i.val < v.length
  · rw [List.getD, List.getD, List.getElem?_eq_getElem (by simpa using hi),
      List.getElem?_eq_getElem hi, Option.getD_some, Option.getD_some, List.getElem_map]
    cases v[i.val] <;> rfl
  · have hle : v.length ≤ i.val := Nat.le_of_not_lt hi
    rw [List.getD, List.getD, List.getElem?_eq_none (by simpa using hle),
      List.getElem?_eq_none hle, Option.getD_none, Option.getD_none, bitEquiv_symm_false,
      Nat.cast_zero]

private theorem bitsToZMod_zmodVecToBits (n : ℕ) (v : List ℕ) :
    bitsToZMod n (zmodVecToBits v) = toZModVec 2 n v := by
  ext i
  simp only [bitsToZMod, toZModVec_apply, zmodVecToBits]
  by_cases hi : i.val < v.length
  · rw [List.getD, List.getD, List.getElem?_eq_getElem (by simpa using hi),
      List.getElem?_eq_getElem hi, Option.getD_some, Option.getD_some, List.getElem_map, natToBool]
    have hm : v[i.val] % 2 = 0 ∨ v[i.val] % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hm with h0 | h1
    · simp only [h0, zero_ne_one, decide_false, bitEquiv_symm_false]
      rw [← ZMod.natCast_mod, h0, Nat.cast_zero]
    · simp only [h1, decide_true, bitEquiv_symm_true]
      rw [← ZMod.natCast_mod, h1, Nat.cast_one]
  · have hle : v.length ≤ i.val := Nat.le_of_not_lt hi
    rw [List.getD, List.getD, List.getElem?_eq_none (by simpa using hle),
      List.getElem?_eq_none hle, Option.getD_none, Option.getD_none, bitEquiv_symm_false,
      Nat.cast_zero]

private def matRowsZMod (r c : ℕ) (Mbits : List Bool) : List (List ℕ) :=
  (List.range r).map fun i => bitsToZModVec (listRow c i Mbits)

/-- Test whether an `r × c` matrix word over `ZMod 2` has full row rank `r`. -/
def isFullRankBits (r c : ℕ) (Mbits : List Bool) : Bool :=
  decide ((vecListInsert 2 [] (matRowsZMod r c Mbits)).length = r)

private def matColsAugRows (r c : ℕ) (Mbits : List Bool) : List (List ℕ) :=
  (List.range c).map fun j =>
    (List.range r).map (fun i => Bool.toNat (Mbits.getD (i * c + j) false)) ++
      (List.range c).map (fun l => if l == j then 1 else 0)

private def colAugBasis (r c : ℕ) (Mbits : List Bool) : PivotBasis :=
  vecListInsert 2 [] (matColsAugRows r c Mbits)

/-- Compute a `(c - r) × c` matrix word `D` orthogonal to `M` (`M * Dᵀ = 0`). -/
def dualMatrixBits (r c : ℕ) (Mbits : List Bool) : List Bool :=
  ((colAugBasis r c Mbits).filter (fun pr => decide (r ≤ pr.index))).flatMap fun pr =>
    zmodVecToBits (pr.row.drop r)

/-- Compute a preimage word `c₀` of length `c` such that `M *ᵥ c₀ = s` when `M` has full row
rank `r`. -/
def preimageBits (r c : ℕ) (Mbits sbits : List Bool) : List Bool :=
  let pivB := (colAugBasis r c Mbits).filter (fun pr => decide (pr.index < r))
  let target := bitsToZModVec (listRow r 0 sbits) ++ List.replicate c 0
  zmodVecToBits ((reduceVec 2 pivB target).drop r)

private def unitBitWord (r i : ℕ) : List Bool :=
  (List.range r).map fun l => decide (l = i)

/-- Compute a `c × r` right-inverse matrix word `R` such that `M * R = 1` when `M` has full row
rank `r`. -/
def rightInverseBits (r c : ℕ) (Mbits : List Bool) : List Bool :=
  transposeBits r c ((List.range r).flatMap fun i => preimageBits r c Mbits (unitBitWord r i))

/-! ### Correctness of `isFullRankBits`, `dualMatrixBits`, `preimageBits`, and `rightInverseBits` -/

private theorem isPivotBasis_nil (p N : ℕ) : IsPivotBasis p N [] :=
  ⟨fun _ h => (nomatch h), List.Pairwise.nil⟩

private theorem isPivotBasis_filter {p N : ℕ} {B : PivotBasis} (hB : IsPivotBasis p N B)
    (pred : PivotRow → Bool) : IsPivotBasis p N (B.filter pred) :=
  ⟨fun pr hpr => hB.1 pr (List.mem_of_mem_filter hpr), hB.2.filter _⟩

private theorem linearIndependent_pivotBasis {p N : ℕ} (hp : p.Prime) {B : PivotBasis}
    (hB : IsPivotBasis p N B) :
    LinearIndependent (ZMod p) (fun i : Fin B.length => toZModVec p N B[i.val].row) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hall : ∀ k ≤ B.length, ∀ i : Fin B.length, i.val < k → c i = 0 := by
    intro k hk
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      have hklt : k < B.length := hk
      have hprev : ∀ i : Fin B.length, i.val < k → c i = 0 := ih (Nat.le_of_lt hk)
      have hsum_k : (∑ i : Fin B.length, c i • toZModVec p N B[i.val].row)
          ⟨B[k].index, (hB.1 _ (List.getElem_mem hklt)).1⟩ = 0 := congrFun hc _
      have hterm : ∀ i : Fin B.length,
          (c i • toZModVec p N B[i.val].row) ⟨B[k].index, (hB.1 _ (List.getElem_mem hklt)).1⟩ =
            if i = ⟨k, hklt⟩ then c i else 0 := fun i => by
        rcases lt_trichotomy i.val k with hilt | hreq | higt
        · simp [hprev i hilt, Fin.ext_iff, hilt.ne]
        · have hi_eq : i = ⟨k, hklt⟩ := Fin.ext hreq
          have hrow : B[i.val].row.getD B[k].index 0 = 1 := by
            simpa [hreq] using (hB.1 B[k] (List.getElem_mem hklt)).2.2.2
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [toZModVec_apply, hrow, hi_eq]
          simp
        · have hrel := (List.pairwise_iff_getElem.mp hB.2 k i.val hklt i.isLt higt).2
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [toZModVec_apply, hrel]
          simp [Fin.ext_iff, higt.ne']
      have hsum_k : (∑ i : Fin B.length, c i • toZModVec p N B[i.val].row)
          ⟨B[k].index, (hB.1 _ (List.getElem_mem hklt)).1⟩ = 0 := congrFun hc _
      simp only [Finset.sum_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_k
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact hprev i h
      · have hi_eq : i = ⟨k, hklt⟩ := Fin.ext h
        subst hi_eq
        exact hsum_k
  exact fun i => hall B.length le_rfl i i.isLt

private theorem finrank_spanOfBasis {p N : ℕ} (hp : p.Prime) {B : PivotBasis}
    (hB : IsPivotBasis p N B) :
    Module.finrank (ZMod p) (spanOfBasis p N B) = B.length := by
  have : Fact p.Prime := ⟨hp⟩
  let vFn : Fin B.length → Fin N → ZMod p := fun i => toZModVec p N B[i.val].row
  have hli := linearIndependent_pivotBasis hp hB
  have hsp : Submodule.span (ZMod p) (Set.range vFn) = spanOfBasis p N B := by
    unfold spanOfBasis
    congr 1
    ext w
    simp only [Set.mem_range, Set.mem_ofPred_eq, vFn]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨B[i.val], List.getElem_mem i.isLt, rfl⟩
    · rintro ⟨pr, hpr, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpr
      exact ⟨⟨i, hi⟩, rfl⟩
  rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]

theorem isFullRankBits_eq_true_iff (r c : ℕ) (Mbits : List Bool) :
    isFullRankBits r c Mbits = true ↔ (matFromBits r c Mbits).rank = r := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨hp⟩
  have hrows : ∀ v ∈ matRowsZMod r c Mbits, v.length = c := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨i, _, rfl⟩
    simp
  have hB : IsPivotBasis 2 c (vecListInsert 2 [] (matRowsZMod r c Mbits)) :=
    isPivotBasis_vecListInsert hp (isPivotBasis_nil 2 c) hrows
  have hspan : spanOfBasis 2 c (vecListInsert 2 [] (matRowsZMod r c Mbits)) =
      Submodule.span (ZMod 2) (Set.range (matFromBits r c Mbits)) := by
    rw [spanOfBasis_vecListInsert hp (isPivotBasis_nil 2 c) hrows, spanOfBasis_nil, bot_sup_eq]
    congr 1
    ext w
    simp only [matRowsZMod, List.mem_map, List.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨i, hi, rfl⟩, rfl⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      ext j
      rw [toZModVec_bitsToZModVec, bitsToZMod, matFromBits_apply, getD_listRow j.isLt]
    · rintro ⟨i, rfl⟩
      refine ⟨bitsToZModVec (listRow c i.val Mbits), ⟨i.val, i.isLt, rfl⟩, ?_⟩
      ext j
      rw [toZModVec_bitsToZModVec, bitsToZMod, matFromBits_apply, getD_listRow j.isLt]
  have hfin : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (matFromBits r c Mbits))) =
      (matFromBits r c Mbits).rank :=
    Matrix.finrank_span_range_row (matFromBits r c Mbits)
  rw [isFullRankBits, decide_eq_true_eq, ← finrank_spanOfBasis hp hB, hspan, hfin]

private theorem matColsAugRows_mem_len {r c : ℕ} {Mbits : List Bool} :
    ∀ v ∈ matColsAugRows r c Mbits, v.length = r + c := by
  intro v hv
  rcases List.mem_map.mp hv with ⟨j, _, rfl⟩
  simp

private noncomputable def augMap {r c : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod 2)) :
    (Fin c → ZMod 2) →ₗ[ZMod 2] (Fin (r + c) → ZMod 2) where
  toFun u := Fin.addCases (Matrix.mulVec M u) u
  map_add' u v := by
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;>
      simp [Matrix.mulVec_add, Fin.addCases_left, Fin.addCases_right]
  map_smul' a u := by
    ext idx
    refine Fin.addCases (fun i => ?_) (fun j => ?_) idx <;>
      simp [Matrix.mulVec_smul, Fin.addCases_left, Fin.addCases_right]

private theorem augMap_injective {r c : ℕ} (M : Matrix (Fin r) (Fin c) (ZMod 2)) :
    Function.Injective (augMap M) := by
  intro u v h
  ext j
  have h' := congrFun h (Fin.natAdd r j)
  simpa [augMap] using h'

private theorem toZModVec_augCol (r c : ℕ) (Mbits : List Bool) (j : Fin c) :
    toZModVec 2 (r + c)
      ((List.range r).map (fun i => Bool.toNat (Mbits.getD (i * c + j.val) false)) ++
        (List.range c).map (fun l => if l == j.val then 1 else 0)) =
      augMap (matFromBits r c Mbits) (Pi.single j 1) := by
  ext idx
  refine Fin.addCases (fun i => ?_) (fun l => ?_) idx
  · simp only [Fin.addCases_left, toZModVec_apply, augMap, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.val_castAdd, Matrix.mulVec_single, Matrix.col_apply, op_smul_eq_smul, one_smul, List.getD]
    rw [List.getElem?_append_left (by simp [i.isLt]),
      List.getElem?_eq_getElem (by simp [i.isLt]), Option.getD_some,
      List.getElem_map, List.getElem_range, matFromBits_apply]
    cases hbit : Mbits[i.val * c + j.val]?.getD false <;> simp [Bool.toNat, hbit]
  · simp only [Fin.addCases_right, toZModVec_apply, augMap, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.val_natAdd, List.getD]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem (by simp [l.isLt]), Option.getD_some,
      List.getElem_map, List.getElem_range]
    by_cases hlj : l = j
    · subst hlj; simp
    · have hne : l.val ≠ j.val := fun h => hlj (Fin.ext h)
      simp [hlj, hne]

private theorem spanOfBasis_colAugBasis (r c : ℕ) (Mbits : List Bool) :
    spanOfBasis 2 (r + c) (colAugBasis r c Mbits) =
      LinearMap.range (augMap (matFromBits r c Mbits)) := by
  have hp : Nat.Prime 2 := Nat.prime_two
  rw [colAugBasis, spanOfBasis_vecListInsert hp (isPivotBasis_nil 2 (r + c))
    matColsAugRows_mem_len, spanOfBasis_nil, bot_sup_eq]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro w ⟨v, hv, rfl⟩
    rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact ⟨Pi.single ⟨j, hj⟩ 1, (toZModVec_augCol r c Mbits ⟨j, hj⟩).symm⟩
  · rintro _ ⟨u, rfl⟩
    have hu : u = ∑ j : Fin c, u j • Pi.single j 1 := by
      simpa using (Pi.basisFun (ZMod 2) (Fin c)).sum_equivFun u |>.symm
    rw [hu, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩,
        (toZModVec_augCol r c Mbits j).symm⟩)

private theorem isPivotBasis_colAugBasis (r c : ℕ) (Mbits : List Bool) :
    IsPivotBasis 2 (r + c) (colAugBasis r c Mbits) :=
  isPivotBasis_vecListInsert Nat.prime_two (isPivotBasis_nil 2 (r + c)) matColsAugRows_mem_len

private theorem length_colAugBasis (r c : ℕ) (Mbits : List Bool) :
    (colAugBasis r c Mbits).length = c := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← finrank_spanOfBasis Nat.prime_two (isPivotBasis_colAugBasis r c Mbits),
    spanOfBasis_colAugBasis, LinearMap.finrank_range_of_inj (augMap_injective _),
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem drop_toZModVec_eq {r c : ℕ} {v : List ℕ} :
    bitsToZMod c (zmodVecToBits (v.drop r)) =
      fun j => toZModVec 2 (r + c) v (Fin.natAdd r j) := by
  ext j
  rw [bitsToZMod_zmodVecToBits]
  simp [toZModVec_apply, List.getD, List.getElem?_drop]

private theorem colAugBasis_zero_lt (r c : ℕ) (Mbits : List Bool) :
    ∀ pr ∈ colAugBasis r c Mbits, ∀ i < pr.index, pr.row.getD i 0 = 0 :=
  getD_eq_zero_of_lt_index_vecListInsert (fun _ h => by cases h)

private theorem ker_spanOfBasis_colAug {r c : ℕ} {Mbits : List Bool} {Bsub : PivotBasis}
    (hsub : ∀ pr ∈ Bsub, pr ∈ colAugBasis r c Mbits ∧ r ≤ pr.index) :
    spanOfBasis 2 (r + c) Bsub ≤
      Submodule.map (augMap (matFromBits r c Mbits))
        (Cslib.Code.parityCheckCode (matFromBits r c Mbits)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨pr, hpr, rfl⟩
  obtain ⟨hmem, hge⟩ := hsub pr hpr
  have hmem_span : toZModVec 2 (r + c) pr.row ∈ spanOfBasis 2 (r + c) (colAugBasis r c Mbits) :=
    Submodule.subset_span ⟨pr, hmem, rfl⟩
  rw [spanOfBasis_colAugBasis] at hmem_span
  obtain ⟨u, hu⟩ := hmem_span
  refine ⟨u, ?_, hu⟩
  rw [SetLike.mem_coe, Cslib.Code.mem_parityCheckCode]
  ext i
  have h0 : toZModVec 2 (r + c) pr.row (Fin.castAdd c i) = 0 := by
    rw [toZModVec_apply, Fin.val_castAdd,
      colAugBasis_zero_lt r c Mbits pr hmem i.val (i.isLt.trans_le hge), Nat.cast_zero]
  have h1 := congrFun hu (Fin.castAdd c i)
  dsimp only [augMap, LinearMap.coe_mk, AddHom.coe_mk] at h1
  rw [Fin.addCases_left] at h1
  exact h1.trans h0

private theorem split_colAug_basis_counts {r c : ℕ} {Mbits : List Bool}
    (hrank : (matFromBits r c Mbits).rank = r) :
    ((colAugBasis r c Mbits).filter (fun pr => decide (pr.index < r))).length = r ∧
    ((colAugBasis r c Mbits).filter (fun pr => decide (r ≤ pr.index))).length = c - r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set B := colAugBasis r c Mbits
  have hB := isPivotBasis_colAugBasis r c Mbits
  set Bp := B.filter (fun pr => decide (pr.index < r))
  set Bk := B.filter (fun pr => decide (r ≤ pr.index))
  have hlen_sum : Bp.length + Bk.length = c := by
    have h := (@List.length_eq_length_filter_add PivotRow B
      (fun pr => decide (pr.index < r))).symm
    have hnot : (B.filter (fun pr => !decide (pr.index < r))) = Bk := by
      congr 1; funext pr; cases Nat.lt_or_ge pr.index r with
      | inl hlt => simp [hlt, Nat.not_le_of_gt hlt]
      | inr hge => simp [Nat.not_lt_of_ge hge, hge]
    rw [hnot, length_colAugBasis] at h
    exact h
  have hBp_le : Bp.length ≤ r := by
    have hinj : Function.Injective (fun i : Fin Bp.length => (⟨Bp[i.val].index,
        of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2⟩ : Fin r)) := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact (List.pairwise_iff_getElem.mp (isPivotBasis_filter hB _).2 _ _ i.isLt j.isLt hlt).1
          (congrArg Fin.val hij)
      · exact (List.pairwise_iff_getElem.mp (isPivotBasis_filter hB _).2 _ _ j.isLt i.isLt hgt).1
          (congrArg Fin.val hij).symm
    simpa using Fintype.card_le_of_injective _ hinj
  have hrc : r ≤ c := hrank ▸ (matFromBits r c Mbits).rank_le_card_width.trans (by simp)
  have hBk_le : Bk.length ≤ c - r := by
    have hk_sub := ker_spanOfBasis_colAug (Mbits := Mbits) (Bsub := Bk) fun pr hpr => by
      have hm := List.mem_filter.mp hpr
      exact ⟨hm.1, of_decide_eq_true hm.2⟩
    have hfin := Submodule.finrank_mono hk_sub
    rw [finrank_spanOfBasis Nat.prime_two (isPivotBasis_filter hB _)] at hfin
    have hmap : Module.finrank (ZMod 2)
        (Submodule.map (augMap (matFromBits r c Mbits))
          (Cslib.Code.parityCheckCode (matFromBits r c Mbits))) =
        Module.finrank (ZMod 2) (Cslib.Code.parityCheckCode (matFromBits r c Mbits)) :=
      (Submodule.equivMapOfInjective (augMap (matFromBits r c Mbits))
        (augMap_injective _) _).finrank_eq.symm
    have hker := Cslib.Code.finrank_parityCheckCode_add_rank (matFromBits r c Mbits)
    rw [hrank, Fintype.card_fin] at hker
    rw [hmap] at hfin
    have hker_le : Module.finrank (ZMod 2)
        (Cslib.Code.parityCheckCode (matFromBits r c Mbits)) = c - r := by
      omega
    exact hfin.trans_eq hker_le
  change Bp.length = r ∧ Bk.length = c - r
  omega

private theorem dualMatrixBits_row {r c : ℕ} {Mbits : List Bool}
    (hrank : (matFromBits r c Mbits).rank = r) (i : Fin (c - r)) :
    (fun j => matFromBits (c - r) c (dualMatrixBits r c Mbits) i j) =
      bitsToZMod c (zmodVecToBits
        (List.drop r (((colAugBasis r c Mbits).filter (fun pr => decide (r ≤ pr.index)))[i.val]'(
          Nat.lt_of_lt_of_eq i.isLt (split_colAug_basis_counts hrank).2.symm)).row)) := by
  have hB := isPivotBasis_colAugBasis r c Mbits
  set Bk := (colAugBasis r c Mbits).filter (fun pr => decide (r ≤ pr.index))
  have hcounts := (split_colAug_basis_counts hrank).2
  have hi_lt : i.val < Bk.length := Nat.lt_of_lt_of_eq i.isLt hcounts.symm
  have hrow_len : ∀ pr ∈ Bk, (zmodVecToBits (pr.row.drop r)).length = c := fun pr hpr => by
    have hlen := (hB.1 pr (List.mem_filter.mp hpr).1).2.1
    simp [hlen]
  have hrow_l : listRow c i.val (dualMatrixBits r c Mbits) =
      zmodVecToBits (List.drop r Bk[i.val].row) := by
    simpa [dualMatrixBits] using listRow_flatMap_append
      (fun pr : PivotRow => zmodVecToBits (pr.row.drop r)) Bk hrow_len [] i.val hi_lt
  ext j
  rw [matFromBits_apply, bitsToZMod, ← getD_listRow j.isLt, hrow_l]

private theorem dualMatrixBits_ker {r c : ℕ} {Mbits : List Bool}
    (hrank : (matFromBits r c Mbits).rank = r) (i : Fin (c - r)) :
    Matrix.mulVec (matFromBits r c Mbits)
      (matFromBits (c - r) c (dualMatrixBits r c Mbits) i) = 0 := by
  have hB := isPivotBasis_colAugBasis r c Mbits
  set Bk := (colAugBasis r c Mbits).filter (fun pr => decide (r ≤ pr.index))
  have hcounts := (split_colAug_basis_counts hrank).2
  have hi_lt : i.val < Bk.length := Nat.lt_of_lt_of_eq i.isLt hcounts.symm
  have hk_sub := ker_spanOfBasis_colAug (Mbits := Mbits) (Bsub := Bk) fun pr hpr =>
    ⟨(List.mem_filter.mp hpr).1, of_decide_eq_true (List.mem_filter.mp hpr).2⟩
  have hin : toZModVec 2 (r + c) Bk[i.val].row ∈ spanOfBasis 2 (r + c) Bk :=
    Submodule.subset_span ⟨_, List.getElem_mem hi_lt, rfl⟩
  obtain ⟨u, hu_ker, hu_eq⟩ := hk_sub hin
  have hu_vec : u = matFromBits (c - r) c (dualMatrixBits r c Mbits) i := by
    ext j
    have hrowj := congrFun (dualMatrixBits_row hrank i) j
    rw [drop_toZModVec_eq] at hrowj
    rw [hrowj]
    simpa [augMap, LinearMap.coe_mk, AddHom.coe_mk] using congrFun hu_eq (Fin.natAdd r j)
  exact hu_vec ▸ Cslib.Code.mem_parityCheckCode.mp hu_ker

theorem dualMatrixBits_spec {r c : ℕ} {Mbits : List Bool}
    (hrank : (matFromBits r c Mbits).rank = r) :
    matFromBits r c Mbits * (matFromBits (c - r) c (dualMatrixBits r c Mbits)).transpose = 0 ∧
      (matFromBits (c - r) c (dualMatrixBits r c Mbits)).rank = c - r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hB := isPivotBasis_colAugBasis r c Mbits
  set Bk := (colAugBasis r c Mbits).filter (fun pr => decide (r ≤ pr.index))
  have hcounts := (split_colAug_basis_counts hrank).2
  have hBk_piv : IsPivotBasis 2 (r + c) Bk := isPivotBasis_filter hB _
  set D := matFromBits (c - r) c (dualMatrixBits r c Mbits)
  have hrowD : ∀ i : Fin (c - r), D i =
      bitsToZMod c (zmodVecToBits
        (List.drop r (Bk[i.val]'(Nat.lt_of_lt_of_eq i.isLt hcounts.symm)).row)) :=
    fun i => dualMatrixBits_row hrank i
  refine ⟨?_, ?_⟩
  · ext p i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congrFun (dualMatrixBits_ker hrank i) p
  · have hli : LinearIndependent (ZMod 2) (fun i : Fin (c - r) => D i) := by
      rw [Fintype.linearIndependent_iff]
      intro coeff hsum
      have haug_sum : ∑ i : Fin (c - r), coeff i •
          toZModVec 2 (r + c) (Bk[i.val]'(Nat.lt_of_lt_of_eq i.isLt hcounts.symm)).row = 0 := by
        ext idx
        refine Fin.addCases (fun p => ?_) (fun j => ?_) idx
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            toZModVec_apply, Fin.val_castAdd]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hi_lt : i.val < Bk.length := Nat.lt_of_lt_of_eq i.isLt hcounts.symm
          have hm := List.mem_filter.mp (List.getElem_mem hi_lt)
          rw [colAugBasis_zero_lt r c Mbits _ hm.1 p.val (p.isLt.trans_le (of_decide_eq_true hm.2)),
            Nat.cast_zero, mul_zero]
        · have hrow_j : ∀ i : Fin (c - r),
              toZModVec 2 (r + c) (Bk[i.val]'(Nat.lt_of_lt_of_eq i.isLt hcounts.symm)).row
                (Fin.natAdd r j) = D i j := by
            intro i
            have h1 := congrFun (hrowD i) j
            rw [drop_toZModVec_eq] at h1
            exact h1.symm
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
            Fin.addCases_right, hrow_j] using congrFun hsum j
      have hBk_li := Fintype.linearIndependent_iff.mp
        (linearIndependent_pivotBasis Nat.prime_two hBk_piv)
      have hfin := hBk_li (fun i => coeff (Fin.cast hcounts i)) (by
        rw [← Equiv.sum_comp (Fin.castOrderIso hcounts).toEquiv.symm]
        exact (Finset.sum_congr rfl fun i _ => rfl).trans haug_sum)
      exact fun i => hfin (Fin.cast hcounts.symm i)
    exact (LinearIndependent.rank_matrix (M := D) hli).trans (Fintype.card_fin _)

theorem length_preimageBits_eq (r c : ℕ) (Mbits sbits : List Bool) :
    (preimageBits r c Mbits sbits).length = c := by
  have hB := isPivotBasis_colAugBasis r c Mbits
  set Bp := (colAugBasis r c Mbits).filter (fun pr => decide (pr.index < r))
  have hBp_piv := isPivotBasis_filter hB (fun pr => decide (pr.index < r))
  have hred := Cslib.Complexity.ZModLinAlg.reduceVec_length (p := 2) (N := r + c)
    (fun pr hpr => (hBp_piv.1 pr hpr).2.1)
    (show (bitsToZModVec (listRow r 0 sbits) ++ List.replicate c 0).length = r + c by simp)
  unfold preimageBits
  simp [hred]

private theorem preimageBits_pivot_bij {r c : ℕ} {Mbits : List Bool}
    (hrank : (matFromBits r c Mbits).rank = r) :
    let Bp := (colAugBasis r c Mbits).filter (fun pr => decide (pr.index < r))
    Function.Bijective (fun i : Fin Bp.length => (⟨Bp[i.val].index,
      of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2⟩ : Fin r)) := by
  intro Bp
  have hBp_piv := isPivotBasis_filter (isPivotBasis_colAugBasis r c Mbits)
    (fun pr => decide (pr.index < r))
  have hcounts := (split_colAug_basis_counts hrank).1
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij => ?_, by simpa [Fintype.card_fin] using hcounts⟩
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact (List.pairwise_iff_getElem.mp hBp_piv.2 _ _ i.isLt j.isLt hlt).1
      (congrArg Fin.val hij)
  · exact (List.pairwise_iff_getElem.mp hBp_piv.2 _ _ j.isLt i.isLt hgt).1
      (congrArg Fin.val hij).symm

private theorem preimageBits_target_prefix {r c : ℕ} (sbits : List Bool) (i : Fin r) :
    toZModVec 2 (r + c) (bitsToZModVec (listRow r 0 sbits) ++ List.replicate c 0)
      (Fin.castAdd c i) = bitsToZMod r sbits i := by
  rw [toZModVec_apply, Fin.val_castAdd, List.getD,
    List.getElem?_append_left (by simp [i.isLt]),
    List.getElem?_eq_getElem (by simp [i.isLt]), Option.getD_some]
  unfold bitsToZModVec
  rw [List.getElem_map, getElem_listRow (word := sbits) i.isLt, bitsToZMod]
  simp only [Nat.zero_mul, Nat.zero_add]
  cases sbits.getD i.val false <;> simp [Bool.toNat, bitEquiv_symm_false, bitEquiv_symm_true]

theorem preimageBits_spec {r c : ℕ} {Mbits sbits : List Bool}
    (hrank : (matFromBits r c Mbits).rank = r) :
    Matrix.mulVec (matFromBits r c Mbits) (bitsToZMod c (preimageBits r c Mbits sbits)) =
      bitsToZMod r sbits := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hB := isPivotBasis_colAugBasis r c Mbits
  set Bp := (colAugBasis r c Mbits).filter (fun pr => decide (pr.index < r))
  have hBp_piv : IsPivotBasis 2 (r + c) Bp := isPivotBasis_filter hB _
  set target := bitsToZModVec (listRow r 0 sbits) ++ List.replicate c 0
  have htlen : target.length = r + c := by simp [target]
  set res := reduceVec 2 Bp target
  have hsub := Cslib.Complexity.ZModLinAlg.reduceVec_sub_mem_span (B := Bp) (v := target)
    Nat.zero_lt_two (fun pr hpr => (hBp_piv.1 pr hpr).2.1) htlen
  have hspan_sub : spanOfBasis 2 (r + c) Bp ≤ spanOfBasis 2 (r + c) (colAugBasis r c Mbits) :=
    Submodule.span_le.mpr fun _ ⟨pr, hpr, _⟩ =>
      by subst_vars; exact Submodule.subset_span ⟨pr, (List.mem_filter.mp hpr).1, rfl⟩
  have hmem := hspan_sub hsub
  rw [spanOfBasis_colAugBasis] at hmem
  obtain ⟨u, hu⟩ := hmem
  have hpiv_bij := preimageBits_pivot_bij hrank
  have hres0 : ∀ i : Fin r, toZModVec 2 (r + c) res (Fin.castAdd c i) = 0 := fun i => by
    obtain ⟨j, hj⟩ := hpiv_bij.2 i
    have hz := Cslib.Complexity.ZModLinAlg.reduceVec_pivot_zero Nat.zero_lt_two hBp_piv htlen
      Bp[j.val] (List.getElem_mem j.isLt)
    have hidx : Bp[j.val].index = i.val := congrArg Fin.val hj
    rw [toZModVec_apply, Fin.val_castAdd, ← hidx, hz, Nat.cast_zero]
  have hu_eq : u = bitsToZMod c (preimageBits r c Mbits sbits) := by
    ext j
    have hj := congrFun hu (Fin.natAdd r j)
    have hpref_len : (bitsToZModVec (listRow r 0 sbits)).length = r := by simp
    have ht0 : toZModVec 2 (r + c) target (Fin.natAdd r j) = 0 := by
      simp only [target, toZModVec_apply, Fin.val_natAdd, List.getD]
      rw [List.getElem?_append_right (by omega), hpref_len, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem (by simp [j.isLt]), Option.getD_some,
        List.getElem_replicate, Nat.cast_zero]
    have hrhs : toZModVec 2 (r + c) res (Fin.natAdd r j) =
        bitsToZMod c (preimageBits r c Mbits sbits) j := by
      rw [preimageBits, drop_toZModVec_eq]
    change (augMap (matFromBits r c Mbits) u) (Fin.natAdd r j) =
      toZModVec 2 (r + c) res (Fin.natAdd r j) -
        toZModVec 2 (r + c) target (Fin.natAdd r j) at hj
    dsimp only [augMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply] at hj
    rw [Fin.addCases_right, hrhs, ht0, sub_zero] at hj
    exact hj
  rw [← hu_eq]
  ext i
  have hi := congrFun hu (Fin.castAdd c i)
  change (augMap (matFromBits r c Mbits) u) (Fin.castAdd c i) =
    toZModVec 2 (r + c) res (Fin.castAdd c i) - toZModVec 2 (r + c) target (Fin.castAdd c i) at hi
  dsimp only [augMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply] at hi
  rw [Fin.addCases_left, hres0 i, preimageBits_target_prefix sbits i, zero_sub] at hi
  have hneg (x : ZMod 2) : -x = x := by fin_cases x <;> rfl
  exact hi.trans (hneg _)

theorem length_rightInverseBits (r c : ℕ) (Mbits : List Bool) :
    (rightInverseBits r c Mbits).length = c * r := by
  simp [rightInverseBits]

theorem rightInverseBits_spec {r c : ℕ} {Mbits : List Bool}
    (hrank : (matFromBits r c Mbits).rank = r) :
    matFromBits r c Mbits * matFromBits c r (rightInverseBits r c Mbits) = 1 := by
  have hcol_len : ∀ i ∈ List.range r, (preimageBits r c Mbits (unitBitWord r i)).length = c :=
    fun i _ => length_preimageBits_eq r c Mbits (unitBitWord r i)
  rw [rightInverseBits, matFromBits_transposeBits]
  ext i j
  have hrow : listRow c j.val
      ((List.range r).flatMap fun l => preimageBits r c Mbits (unitBitWord r l)) =
      preimageBits r c Mbits (unitBitWord r j.val) := by
    have h := listRow_flatMap_append (fun l => preimageBits r c Mbits (unitBitWord r l))
      (List.range r) hcol_len [] j.val (by simp)
    simpa using h
  have hj_col : ∀ l : Fin c,
      (matFromBits r c
        ((List.range r).flatMap fun l => preimageBits r c Mbits (unitBitWord r l))).transpose l j =
      bitsToZMod c (preimageBits r c Mbits (unitBitWord r j.val)) l := fun l => by
    simp only [Matrix.transpose_apply, matFromBits_apply, bitsToZMod, ← getD_listRow l.isLt, hrow]
  rw [Matrix.mul_apply]
  have hmul : (∑ l : Fin c, matFromBits r c Mbits i l *
      (matFromBits r c ((List.range r).flatMap fun l =>
        preimageBits r c Mbits (unitBitWord r l))).transpose l j) =
      Matrix.mulVec (matFromBits r c Mbits)
        (bitsToZMod c (preimageBits r c Mbits (unitBitWord r j.val))) i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hj_col l]
  rw [hmul, preimageBits_spec hrank, Matrix.one_apply]
  rw [bitsToZMod, unitBitWord, List.getD,
    List.getElem?_eq_getElem (by simp [i.isLt]), Option.getD_some,
    List.getElem_map, List.getElem_range]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hne]

/-! ### Polynomial-time Turing machine certificates -/

open ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Pointwise XOR of computed words is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vecXorBits {u v : α → List Bool}
    (hu : ComputableInPolyTime u input encBits) (hv : ComputableInPolyTime v input encBits) :
    ComputableInPolyTime (fun a => vecXorBits (u a) (v a)) input encBits :=
  (bitsZipWith Bool.xor).comp (hu.prod hv)

/-- Transposing a matrix word is polynomial time. -/
@[fun_prop]
private theorem computableInPolyTime_transposeBits {r c : α → ℕ} {Mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits) :
    ComputableInPolyTime (fun a => transposeBits (r a) (c a) (Mbits a)) input encBits := by
  unfold transposeBits
  realize_ppt

/-- Row-vector matrix product `m ᵥ* G` on words is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vecMatBits {r c : α → ℕ} {Gbits mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hG : ComputableInPolyTime Gbits input encBits)
    (hm : ComputableInPolyTime mbits input encBits) :
    ComputableInPolyTime (fun a => vecMatBits (r a) (c a) (Gbits a) (mbits a)) input encBits :=
  Cslib.BitString.LinearHash.computableInPolyTime_wordHash hc
    (computableInPolyTime_transposeBits hr hc hG) hm

/-- Row-major matrix bit encoding of a permutation list is polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_permMatBits {n : α → ℕ} {perm : α → List ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hp : ComputableInPolyTime perm input (encList encUnary)) :
    ComputableInPolyTime (fun a => permMatBits (n a) (perm a)) input encBits := by
  unfold permMatBits
  realize_ppt

@[fun_prop]
private theorem computableInPolyTime_boolToNat :
    ComputableInPolyTime Bool.toNat encBool encNat :=
  of_finite Bool.toNat

@[fun_prop]
private theorem computableInPolyTime_natToBool :
    ComputableInPolyTime natToBool encNat encBool := by
  unfold natToBool
  exact (binary_mod' id' (const 2)).decide_eq' (const 1)

@[fun_prop]
private theorem computableInPolyTime_bitsToZModVec {v : α → List Bool}
    (hv : ComputableInPolyTime v input encBits) :
    ComputableInPolyTime (fun a => bitsToZModVec (v a)) input encZModVec := by
  unfold bitsToZModVec
  realize_ppt

@[fun_prop]
private theorem computableInPolyTime_zmodVecToBits {v : α → List ℕ}
    (hv : ComputableInPolyTime v input encZModVec) :
    ComputableInPolyTime (fun a => zmodVecToBits (v a)) input encBits := by
  unfold zmodVecToBits
  realize_ppt

@[fun_prop]
private theorem computableInPolyTime_matRowsZMod {r c : α → ℕ} {Mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits) :
    ComputableInPolyTime (fun a => matRowsZMod (r a) (c a) (Mbits a))
      input (encList encZModVec) := by
  unfold matRowsZMod
  realize_ppt

@[fun_prop]
theorem computableInPolyTime_isFullRankBits {r c : α → ℕ} {Mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits) :
    ComputableInPolyTime (fun a => isFullRankBits (r a) (c a) (Mbits a)) input encBool := by
  unfold isFullRankBits
  realize_ppt

@[fun_prop]
private theorem computableInPolyTime_colAugBasis {r c : α → ℕ} {Mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits) :
    ComputableInPolyTime (fun a => colAugBasis (r a) (c a) (Mbits a)) input encPivotBasis := by
  unfold colAugBasis matColsAugRows
  realize_ppt

@[fun_prop]
theorem computableInPolyTime_dualMatrixBits {r c : α → ℕ} {Mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits) :
    ComputableInPolyTime (fun a => dualMatrixBits (r a) (c a) (Mbits a)) input encBits := by
  unfold dualMatrixBits
  realize_ppt

@[fun_prop]
theorem computableInPolyTime_preimageBits {r c : α → ℕ} {Mbits sbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits)
    (hs : ComputableInPolyTime sbits input encBits) :
    ComputableInPolyTime (fun a => preimageBits (r a) (c a) (Mbits a) (sbits a)) input encBits := by
  unfold preimageBits
  realize_ppt

@[fun_prop]
theorem computableInPolyTime_rightInverseBits {r c : α → ℕ} {Mbits : α → List Bool}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hM : ComputableInPolyTime Mbits input encBits) :
    ComputableInPolyTime (fun a => rightInverseBits (r a) (c a) (Mbits a)) input encBits := by
  unfold rightInverseBits unitBitWord
  realize_ppt

end Cslib.Crypto.Protocols.McEliece
