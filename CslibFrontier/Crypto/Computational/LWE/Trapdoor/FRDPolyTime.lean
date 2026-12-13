/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.FRD
public import CslibFrontier.Foundations.Data.Matrix.Binary
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time FRD matrix evaluation and inversion over `ZMod (2 ^ w)`

This module implements deterministic polynomial-time binary-word evaluation and inversion for the
full-rank-difference (FRD) tag matrices `Cslib.Crypto.LWE.Trapdoor.frdMatrix` over `ZMod (2 ^ w)`,
using the shared row-major binary matrix operations `Cslib.Matrix.buildBinary`,
`Cslib.Matrix.addBinary`, and `Cslib.Matrix.mulBinary`.

Evaluating `frdMatrix` accumulates powers of the lifted companion matrix (`frdMatrixWord`) in `n`
fixed-length matrix multiplications. Inverting any distinct-tag difference `H = H_u - H_v`
(`frdInvWord`) avoids Gaussian elimination completely: it reduces `H` modulo `2`, computes Fermat's
inverse `A ^ (2 ^ n - 2)` in `n - 1` binary matrix squarings and multiplications, lifts back to
`ZMod (2 ^ w)`, and runs `w` quadratic Hensel-lifting steps `Y ↦ Y * (2 - H * Y)`. Because every
intermediate matrix has exact bit length `n * n * w`, both `frdMatrixWord` and `frdInvWord` admit
uniform `ComputableInPolyTime` certificates via `foldlWith_inv` and `iterateWith`.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.frdMatrixWord`: executable FRD tag-matrix evaluation.
* `Cslib.Crypto.LWE.Trapdoor.frdInvWord`: executable Fermat + Hensel FRD matrix inversion over
  `ZMod (2 ^ w)`.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.ofBinary_frdMatrixWord`: `frdMatrixWord` decodes to `frdMatrix`.
* `Cslib.Crypto.LWE.Trapdoor.ofBinary_frdInvWord_eq_inv`: `frdInvWord` computes the exact inverse
  `H⁻¹` for every distinct-tag FRD difference `H = H_u - H_v` (`f` irreducible of degree `n`).
* `Cslib.Crypto.LWE.Trapdoor.computableInPolyTime_frdMatrixWord`,
  `Cslib.Crypto.LWE.Trapdoor.computableInPolyTime_frdInvWord`: uniform polynomial-time Turing
  machine certificates.
-/

public section

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib Cslib.BitString Turing.MultiTapeTM Polynomial
open scoped _root_.Matrix

private def matIdWord (n w : ℕ) : List Bool :=
  Cslib.Matrix.buildBinary n n w fun i j => if i == j then 1 else 0

private def matMod2Word (n w : ℕ) (A : List Bool) : List Bool :=
  Cslib.Matrix.buildBinary n n 1 fun i j => Cslib.Matrix.binaryEntry n w A i j

private def matLiftMod2Word (n w : ℕ) (A : List Bool) : List Bool :=
  Cslib.Matrix.buildBinary n n w fun i j => Cslib.Matrix.binaryEntry n 1 A i j

private theorem ofBinary_matIdWord (n w : ℕ) :
    Cslib.Matrix.ofBinary n n w (matIdWord n w) =
      (1 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) := by
  ext i j
  rw [matIdWord, Cslib.Matrix.ofBinary_buildBinary]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hne]

private theorem ofBinary_matMod2Word {n w : ℕ} (hw : 1 ≤ w) (A : List Bool) :
    Cslib.Matrix.ofBinary n n 1 (matMod2Word n w A) =
      (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).mapMatrix
        (Cslib.Matrix.ofBinary n n w A) := by
  ext i j
  rw [matMod2Word, Cslib.Matrix.ofBinary_buildBinary]
  simp [Cslib.Matrix.ofBinary_apply]

private theorem ofBinary_matLiftMod2Word {n w : ℕ} (hw : 1 ≤ w) (A : List Bool) :
    (ZMod.castHom (dvd_pow_self 2 (by omega : w ≠ 0)) (ZMod 2)).mapMatrix
        (Cslib.Matrix.ofBinary n n w (matLiftMod2Word n w A)) =
      Cslib.Matrix.ofBinary n n 1 A := by
  ext i j
  rw [matLiftMod2Word, Cslib.Matrix.ofBinary_buildBinary]
  simp [Cslib.Matrix.ofBinary_apply]

/-! ### Executable FRD tag-matrix evaluation -/

private def companionWord (n w : ℕ) (polyBits : List Bool) : List Bool :=
  Cslib.Matrix.buildBinary n n w fun i j =>
    if j + 1 == i then 1 else if j + 1 == n then (polyBits.getD i false).toNat else 0

private def frdStep (n w : ℕ) (C : List Bool) (st : List Bool × List Bool) (bit : Bool) :
    List Bool × List Bool :=
  (Cslib.Matrix.mulBinary n n n w st.1 C,
    if bit then Cslib.Matrix.addBinary n n w st.2 st.1 else st.2)

/-- Executable FRD matrix word evaluating `∑ i < n, tag[i] • C ^ i` modulo `2 ^ w`. -/
@[expose] def frdMatrixWord (n w : ℕ) (polyBits tag : List Bool) : List Bool :=
  let C := Cslib.Matrix.buildBinary n n w fun i j =>
    if j + 1 == i then 1 else if j + 1 == n then (polyBits.getD i false).toNat else 0
  let idW := Cslib.Matrix.buildBinary n n w fun i j => if i == j then 1 else 0
  let bits := (List.range n).map fun i => tag.getD i false
  (bits.foldl (fun st bit =>
    (Cslib.Matrix.mulBinary n n n w st.1 C,
      if bit then Cslib.Matrix.addBinary n n w st.2 st.1 else st.2))
    (idW, List.replicate (n * n * w) false)).2

private theorem length_frdStep (n w : ℕ) (C : List Bool) (st : List Bool × List Bool)
    (hst : st.2.length = n * n * w) (bit : Bool) :
    (frdStep n w C st bit).1.length = n * n * w ∧ (frdStep n w C st bit).2.length = n * n * w := by
  cases bit <;> simp [frdStep, Cslib.Matrix.mulBinary, Cslib.Matrix.addBinary, hst]

private theorem ofBinary_frdStep_fold (n w : ℕ) (C : List Bool) (l : List Bool)
    (st : List Bool × List Bool) :
    Cslib.Matrix.ofBinary n n w (l.foldl (frdStep n w C) st).1 =
      Cslib.Matrix.ofBinary n n w st.1 * (Cslib.Matrix.ofBinary n n w C) ^ l.length ∧
    Cslib.Matrix.ofBinary n n w (l.foldl (frdStep n w C) st).2 =
      Cslib.Matrix.ofBinary n n w st.2 +
        ∑ i : Fin l.length,
          ((l[i.val].toNat : ZMod (2 ^ w)) •
            (Cslib.Matrix.ofBinary n n w st.1 * (Cslib.Matrix.ofBinary n n w C) ^ i.val)) := by
  induction l generalizing st with
  | nil => simp
  | cons b l ih =>
    obtain ⟨h1, h2⟩ := ih (frdStep n w C st b)
    have hstep1 : Cslib.Matrix.ofBinary n n w (frdStep n w C st b).1 =
        Cslib.Matrix.ofBinary n n w st.1 * Cslib.Matrix.ofBinary n n w C := by
      simp [frdStep]
    have hstep2 : Cslib.Matrix.ofBinary n n w (frdStep n w C st b).2 =
        Cslib.Matrix.ofBinary n n w st.2 +
          (b.toNat : ZMod (2 ^ w)) • Cslib.Matrix.ofBinary n n w st.1 := by
      cases b <;> simp [frdStep]
    refine ⟨?_, ?_⟩
    · simp only [List.foldl_cons, h1, hstep1, List.length_cons, pow_succ', _root_.Matrix.mul_assoc]
    · simp only [List.foldl_cons, h2, hstep1, hstep2, List.length_cons]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, _root_.Matrix.mul_one, Fin.val_succ, pow_succ',
        _root_.Matrix.mul_assoc, List.getElem_cons_zero, List.getElem_cons_succ, add_assoc]

private theorem ofBinary_replicate_false (rows cols w m : ℕ) :
    Cslib.Matrix.ofBinary rows cols w (List.replicate m false) = 0 := by
  ext i j
  rw [Cslib.Matrix.ofBinary_apply]
  have hrow : listRow w (i.val * cols + j.val) (List.replicate m false) =
      List.replicate w false := by
    simp [listRow, List.drop_replicate, List.take_replicate]
  simp [Cslib.Matrix.binaryEntry, hrow, Nat.foldr_bit_replicate_false]

/-- Decoding `frdMatrixWord n w polyBits tag` equals `frdMatrix w f` on the decoded tag whenever
`f.natDegree = n` and `polyBits` stores the low `n` coefficients of `f`. -/
theorem ofBinary_frdMatrixWord {n w : ℕ} {f : (ZMod 2)[X]} (hn : f.natDegree = n)
    {polyBits : List Bool}
    (hpoly : ∀ i : Fin n, ((polyBits.getD i.val false).toNat : ZMod 2) = f.coeff i.val)
    (tag : List Bool) :
    Cslib.Matrix.ofBinary n n w (frdMatrixWord n w polyBits tag) =
      frdMatrix w f (fun i : Fin n => ((tag.getD i.val false).toNat : ZMod 2)) := by
  have hcomp : Cslib.Matrix.ofBinary n n w (companionWord n w polyBits) =
      _root_.Matrix.of fun r c : Fin n =>
        if c.val + 1 = n then ((f.coeff r.val).val : ZMod (2 ^ w))
        else if r.val = c.val + 1 then 1 else 0 := by
    ext i j
    rw [companionWord, Cslib.Matrix.ofBinary_buildBinary, _root_.Matrix.of_apply,
      _root_.Matrix.of_apply]
    by_cases hjn : j.val + 1 = n
    · have hni : n ≠ i.val := Nat.ne_of_gt i.isLt
      simp only [hjn, hni, beq_iff_eq, ↓reduceIte, ← hpoly i]
      cases polyBits.getD i.val false <;> simp [ZMod.val_one]
    · by_cases hij : j.val + 1 = i.val
      · simp [hij, i.isLt.ne]
      · simp [hjn, hij, Ne.symm hij]
  have hfrd : frdMatrixWord n w polyBits tag =
      (((List.range n).map fun i => tag.getD i false).foldl
        (frdStep n w (companionWord n w polyBits))
        (matIdWord n w, List.replicate (n * n * w) false)).2 := rfl
  rw [hfrd, (ofBinary_frdStep_fold n w _ _ _).2, ofBinary_replicate_false, zero_add,
    ofBinary_matIdWord, hcomp, frdMatrix_eq_sum_pow hn]
  have hlen : ((List.range n).map fun i => tag.getD i false).length = n := by simp
  rw [← Equiv.sum_comp (finCongr hlen.symm)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hget : ((List.range n).map fun k => tag.getD k false)[i.val]'(by simp) =
      tag.getD i.val false := by simp
  simp only [finCongr_apply, Fin.val_cast, _root_.Matrix.one_mul, hget]
  cases tag.getD i.val false <;> simp [ZMod.val_zero, ZMod.val_one]

/-! ### Executable Fermat + Hensel FRD matrix inversion -/

private def powTwoSubTwoStep (n : ℕ) (st : List Bool × List Bool) : List Bool × List Bool :=
  let sq' := Cslib.Matrix.mulBinary n n n 1 st.1 st.1
  (sq', Cslib.Matrix.mulBinary n n n 1 st.2 sq')

private theorem length_powTwoSubTwoStep (n : ℕ) (st : List Bool × List Bool) :
    (powTwoSubTwoStep n st).1.length = n * n ∧ (powTwoSubTwoStep n st).2.length = n * n := by
  simp [powTwoSubTwoStep, Cslib.Matrix.mulBinary]

private theorem ofBinary_powTwoSubTwoStep_iterate (n : ℕ) (A : List Bool) (k : ℕ) :
    Cslib.Matrix.ofBinary n n 1 ((powTwoSubTwoStep n)^[k] (A, matIdWord n 1)).1 =
      (Cslib.Matrix.ofBinary n n 1 A) ^ (2 ^ k) ∧
    Cslib.Matrix.ofBinary n n 1 ((powTwoSubTwoStep n)^[k] (A, matIdWord n 1)).2 =
      (Cslib.Matrix.ofBinary n n 1 A) ^ (2 ^ (k + 1) - 2) := by
  induction k with
  | zero => simp [ofBinary_matIdWord]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h1 : Cslib.Matrix.ofBinary n n 1
        (powTwoSubTwoStep n ((powTwoSubTwoStep n)^[k] (A, matIdWord n 1))).1 =
        (Cslib.Matrix.ofBinary n n 1 A) ^ (2 ^ (k + 1)) := by
      simp only [powTwoSubTwoStep, Cslib.Matrix.ofBinary_mulBinary, ih.1, ← pow_add, pow_succ,
        mul_two]
    have h2 : Cslib.Matrix.ofBinary n n 1
        (powTwoSubTwoStep n ((powTwoSubTwoStep n)^[k] (A, matIdWord n 1))).2 =
        (Cslib.Matrix.ofBinary n n 1 A) ^ (2 ^ (k + 2) - 2) := by
      simp only [powTwoSubTwoStep, Cslib.Matrix.ofBinary_mulBinary, ih.1, ih.2, ← pow_add]
      congr 1
      have hge : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmul : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ, mul_two]
      omega
    exact ⟨h1, h2⟩

private def matHenselStepWord (n w : ℕ) (H Y : List Bool) : List Bool :=
  let HY := Cslib.Matrix.mulBinary n n n w H Y
  let D := Cslib.Matrix.buildBinary n n w fun i j =>
    (if i == j then 2 else 0) + (2 ^ w - Cslib.Matrix.binaryEntry n w HY i j)
  Cslib.Matrix.mulBinary n n n w Y D

private theorem ofBinary_matHenselStepWord (n w : ℕ) (H Y : List Bool) :
    Cslib.Matrix.ofBinary n n w (matHenselStepWord n w H Y) =
      henselStep (Cslib.Matrix.ofBinary n n w H) (Cslib.Matrix.ofBinary n n w Y) := by
  rw [matHenselStepWord, Cslib.Matrix.ofBinary_mulBinary, henselStep]
  congr 1
  ext i j
  rw [Cslib.Matrix.ofBinary_buildBinary, _root_.Matrix.of_apply, _root_.Matrix.sub_apply,
    ← Cslib.Matrix.ofBinary_mulBinary, Cslib.Matrix.ofBinary_apply]
  have hlt := Cslib.Matrix.binaryEntry_lt n w (Cslib.Matrix.mulBinary n n n w H Y) i.val j.val
  have h0 : ((2 ^ w : ℕ) : ZMod (2 ^ w)) = 0 := CharP.cast_eq_zero (ZMod (2 ^ w)) (2 ^ w)
  have htwo : ((if i.val == j.val then 2 else 0 : ℕ) : ZMod (2 ^ w)) =
      (2 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) i j := by
    rw [show (2 : _root_.Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) = 1 + 1 from
      one_add_one_eq_two.symm, _root_.Matrix.add_apply]
    by_cases hij : i = j
    · subst hij
      simp [one_add_one_eq_two]
    · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hne]
  rw [Nat.cast_add, htwo, Nat.cast_sub hlt.le, h0, zero_sub, sub_eq_add_neg]

/-- Executable FRD matrix inversion over `ZMod (2 ^ w)`: reduces `Hword` mod `2`, computes
`A ^ (2 ^ n - 2)` in `n - 1` binary matrix steps, lifts to `ZMod (2 ^ w)`, and runs `w` Hensel
lifting steps `Y ↦ Y * (2 - H * Y)`. -/
@[expose] def frdInvWord (n w : ℕ) (Hword : List Bool) : List Bool :=
  let Hmod2 := Cslib.Matrix.buildBinary n n 1 fun i j => Cslib.Matrix.binaryEntry n w Hword i j
  let idMod2 := Cslib.Matrix.buildBinary n n 1 fun i j => if i == j then 1 else 0
  let Ymod2 := ((fun st : List Bool × List Bool =>
    let sq := Cslib.Matrix.mulBinary n n n 1 st.1 st.1
    (sq, Cslib.Matrix.mulBinary n n n 1 st.2 sq))^[n - 1] (Hmod2, idMod2)).2
  let Y0 := Cslib.Matrix.buildBinary n n w fun i j => Cslib.Matrix.binaryEntry n 1 Ymod2 i j
  (fun Y =>
    let HY := Cslib.Matrix.mulBinary n n n w Hword Y
    let D := Cslib.Matrix.buildBinary n n w fun i j =>
      (if i == j then 2 else 0) + (2 ^ w - Cslib.Matrix.binaryEntry n w HY i j)
    Cslib.Matrix.mulBinary n n n w Y D)^[w] Y0

private theorem ofBinary_matHenselStepWord_iterate (n w : ℕ) (H Y₀ : List Bool) (k : ℕ) :
    Cslib.Matrix.ofBinary n n w ((matHenselStepWord n w H)^[k] Y₀) =
      (henselStep (Cslib.Matrix.ofBinary n n w H))^[k] (Cslib.Matrix.ofBinary n n w Y₀) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ofBinary_matHenselStepWord, ih]

private theorem ofBinary_frdInvWord_mul_eq_one {n w : ℕ} {f : (ZMod 2)[X]}
    (hirr : Irreducible f) (hn : f.natDegree = n) {u v : Fin n → ZMod 2} (huv : u ≠ v)
    {Hword : List Bool}
    (hH : Cslib.Matrix.ofBinary n n w Hword = frdMatrix w f u - frdMatrix w f v) :
    Cslib.Matrix.ofBinary n n w Hword * Cslib.Matrix.ofBinary n n w (frdInvWord n w Hword) = 1 := by
  have hinv : frdInvWord n w Hword =
      (matHenselStepWord n w Hword)^[w]
        (matLiftMod2Word n w
          ((powTwoSubTwoStep n)^[n - 1] (matMod2Word n w Hword, matIdWord n 1)).2) := rfl
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun h => huv <| by
    subst h
    exact Subsingleton.elim _ _
  rw [hinv, ofBinary_matHenselStepWord_iterate]
  refine mul_henselStep_iterate_eq_one _ _ fun hw => ?_
  rw [map_mul, ofBinary_matLiftMod2Word hw, (ofBinary_powTwoSubTwoStep_iterate n _ (n - 1)).2,
    ofBinary_matMod2Word hw, Nat.sub_add_cancel hnpos, hH]
  exact frdMatrix_sub_mul_pow_two_sub_two_mod2 hirr hn hw huv

/-- `frdInvWord` computes the exact Mathlib matrix inverse `H⁻¹` on any distinct-tag FRD difference
`H = frdMatrix w f u - frdMatrix w f v` (`f` irreducible of degree `n`). -/
theorem ofBinary_frdInvWord_eq_inv {n w : ℕ} {f : (ZMod 2)[X]}
    (hirr : Irreducible f) (hn : f.natDegree = n) {u v : Fin n → ZMod 2} (huv : u ≠ v)
    {Hword : List Bool}
    (hH : Cslib.Matrix.ofBinary n n w Hword = frdMatrix w f u - frdMatrix w f v) :
    Cslib.Matrix.ofBinary n n w (frdInvWord n w Hword) = (Cslib.Matrix.ofBinary n n w Hword)⁻¹ :=
  (_root_.Matrix.inv_eq_right_inv (ofBinary_frdInvWord_mul_eq_one hirr hn huv hH)).symm

/-! ### Polynomial-time Turing machine certificates -/

section PolyTime

variable {α : Type} {input : α ↪ List Bool}

private theorem computableInPolyTime_matIdWord {n w : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encUnary) :
    ComputableInPolyTime (fun a => matIdWord (n a) (w a)) input encBits :=
  ComputableInPolyTime.matrixBuildBinary hn hn hw (by polytime)

private theorem computableInPolyTime_matMod2Word {n w : α → ℕ} {A : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encUnary)
    (hA : ComputableInPolyTime A input encBits) :
    ComputableInPolyTime (fun a => matMod2Word (n a) (w a) (A a)) input encBits :=
  ComputableInPolyTime.matrixBuildBinary hn hn (ComputableInPolyTime.const 1) (by polytime)

private theorem computableInPolyTime_matLiftMod2Word {n w : α → ℕ} {A : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encUnary)
    (hA : ComputableInPolyTime A input encBits) :
    ComputableInPolyTime (fun a => matLiftMod2Word (n a) (w a) (A a)) input encBits :=
  ComputableInPolyTime.matrixBuildBinary hn hn hw (by polytime)

private theorem computableInPolyTime_companionWord {n w : α → ℕ} {polyBits : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encUnary)
    (hpoly : ComputableInPolyTime polyBits input encBits) :
    ComputableInPolyTime (fun a => companionWord (n a) (w a) (polyBits a)) input encBits :=
  ComputableInPolyTime.matrixBuildBinary hn hn hw (by polytime)

/-- `frdMatrixWord` is computable in polynomial time for unary `(n, w)` and bit-string
`(polyBits, tag)`. -/
@[fun_prop]
theorem computableInPolyTime_frdMatrixWord {n w : α → ℕ} {polyBits tag : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encUnary)
    (hpoly : ComputableInPolyTime polyBits input encBits)
    (htag : ComputableInPolyTime tag input encBits) :
    ComputableInPolyTime (fun a => frdMatrixWord (n a) (w a) (polyBits a) (tag a))
      input encBits := by
  let encPar := encProd (encProd encUnary encUnary) encBits
  let encSt := encProd encBits encBits
  have hpar : ComputableInPolyTime (fun a => ((n a, w a), companionWord (n a) (w a) (polyBits a)))
      input encPar :=
    (hn.prod hw).prod (computableInPolyTime_companionWord hn hw hpoly)
  have hbits : ComputableInPolyTime
      (fun a => (List.range (n a)).map fun i => (tag a).getD i false) input encBits := by
    polytime
  have hinit : ComputableInPolyTime
      (fun a => (matIdWord (n a) (w a), List.replicate (n a * n a * w a) false)) input encSt := by
    have hzero : ComputableInPolyTime (fun a => List.replicate (n a * n a * w a) false)
        input encBits := by polytime
    exact (computableInPolyTime_matIdWord hn hw).prod hzero
  have hstep : ComputableInPolyTime
      (fun p : (((ℕ × ℕ) × List Bool) × (List Bool × List Bool)) × Bool =>
        frdStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encProd (encProd encPar encSt) encBool) encSt := by
    unfold frdStep
    refine ComputableInPolyTime.prod ?_ ?_
    · fun_prop
    · exact ComputableInPolyTime.ite' (by fun_prop) (by fun_prop) (by fun_prop)
  have hsize : PolyBounded (fun a => (input a).length) (fun a => 3 * (n a * n a * w a) + 1) := by
    have := hn.polyBounded
    have := hw.polyBounded
    growth_poly
  have hfold := ComputableInPolyTime.foldlWith_inv (encA := encBool) (encB := encSt)
    (encL := encBits) (encP := encPar)
    (par := fun a => ((n a, w a), companionWord (n a) (w a) (polyBits a)))
    (list := fun a => (List.range (n a)).map fun i => (tag a).getD i false)
    (init := fun a => (matIdWord (n a) (w a), List.replicate (n a * n a * w a) false))
    (step := fun p st b => frdStep p.1.1 p.1.2 p.2 st b)
    hpar hbits hinit hstep
    (fun a st => st.1.length = n a * n a * w a ∧ st.2.length = n a * n a * w a)
    (fun a => ⟨Cslib.Matrix.length_buildBinary _ _ _ _, List.length_replicate⟩)
    (fun a st b _ hst => length_frdStep (n a) (w a) _ st hst.2 b)
    hsize
    (fun a st hst => by enc_len [encSt, hst.1, hst.2])
  exact (ComputableInPolyTime.snd encBits encBits).comp hfold

private theorem computableInPolyTime_matHenselStepWord {n w : α → ℕ} {H Y : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encUnary)
    (hH : ComputableInPolyTime H input encBits) (hY : ComputableInPolyTime Y input encBits) :
    ComputableInPolyTime (fun a => matHenselStepWord (n a) (w a) (H a) (Y a)) input encBits := by
  unfold matHenselStepWord
  have hD : ComputableInPolyTime
      (fun a => Cslib.Matrix.buildBinary (n a) (n a) (w a) fun i j =>
        (if i == j then 2 else 0) +
          (2 ^ w a - Cslib.Matrix.binaryEntry (n a) (w a)
            (Cslib.Matrix.mulBinary (n a) (n a) (n a) (w a) (H a) (Y a)) i j))
      input encBits :=
    ComputableInPolyTime.matrixBuildBinary hn hn hw (by polytime)
  exact ComputableInPolyTime.matrixMulBinary hn hn hn hw hY hD

private theorem computableInPolyTime_powTwoSubTwoMod2 {n w : α → ℕ} {Hword : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encUnary)
    (hH : ComputableInPolyTime Hword input encBits) :
    ComputableInPolyTime
      (fun a => ((powTwoSubTwoStep (n a))^[n a - 1]
        (matMod2Word (n a) (w a) (Hword a), matIdWord (n a) 1)).2) input encBits := by
  let encSt := encProd encBits encBits
  have hstep1 : ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool) => powTwoSubTwoStep p.1 p.2)
      (encProd encUnary encSt) encSt := by
    unfold powTwoSubTwoStep
    exact ComputableInPolyTime.prod (by fun_prop) (by fun_prop)
  have hinit1 : ComputableInPolyTime
      (fun a => (matMod2Word (n a) (w a) (Hword a), matIdWord (n a) 1)) input encSt :=
    (computableInPolyTime_matMod2Word hn hw hH).prod
      (computableInPolyTime_matIdWord hn (ComputableInPolyTime.const 1))
  have hbound1 : PolyBounded (fun a => (input a).length) (fun a => 3 * (n a * n a) + 1) := by
    have := hn.polyBounded
    growth_poly
  exact (ComputableInPolyTime.snd encBits encBits).comp <|
    ComputableInPolyTime.iterateWith (encState := encSt) (encPar := encUnary)
      (par := n) (count := fun a => n a - 1)
      (init := fun a => (matMod2Word (n a) (w a) (Hword a), matIdWord (n a) 1))
      (step := powTwoSubTwoStep)
      hn (by polytime) hinit1 hstep1 hbound1 (fun a i _ => by
        cases i with
        | zero =>
          enc_len [encSt, Function.iterate_zero, id_eq, matMod2Word, matIdWord,
            Cslib.Matrix.length_buildBinary, Nat.mul_one]
        | succ i =>
          rw [Function.iterate_succ_apply']
          have hlen := length_powTwoSubTwoStep (n a)
            ((powTwoSubTwoStep (n a))^[i] (matMod2Word (n a) (w a) (Hword a), matIdWord (n a) 1))
          enc_len [encSt, hlen.1, hlen.2])

/-- `frdInvWord` is computable in polynomial time for unary `(n, w)` and bit-string `Hword`. -/
@[fun_prop]
theorem computableInPolyTime_frdInvWord {n w : α → ℕ} {Hword : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hw : ComputableInPolyTime w input encUnary)
    (hH : ComputableInPolyTime Hword input encBits) :
    ComputableInPolyTime (fun a => frdInvWord (n a) (w a) (Hword a)) input encBits := by
  let encPar := encProd (encProd encUnary encUnary) encBits
  have hpar : ComputableInPolyTime (fun a => ((n a, w a), Hword a)) input encPar :=
    (hn.prod hw).prod hH
  have hinit2 : ComputableInPolyTime
      (fun a => matLiftMod2Word (n a) (w a)
        ((powTwoSubTwoStep (n a))^[n a - 1]
          (matMod2Word (n a) (w a) (Hword a), matIdWord (n a) 1)).2) input encBits :=
    computableInPolyTime_matLiftMod2Word hn hw (computableInPolyTime_powTwoSubTwoMod2 hn hw hH)
  have hstep2 : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × List Bool =>
        matHenselStepWord p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd encPar encBits) encBits :=
    computableInPolyTime_matHenselStepWord (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hbound2 : PolyBounded (fun a => (input a).length) (fun a => n a * n a * w a) := by
    have := hn.polyBounded
    have := hw.polyBounded
    growth_poly
  exact ComputableInPolyTime.iterateWith (encState := encBits) (encPar := encPar)
    (par := fun a => ((n a, w a), Hword a)) (count := w)
    (init := fun a => matLiftMod2Word (n a) (w a)
      ((powTwoSubTwoStep (n a))^[n a - 1]
        (matMod2Word (n a) (w a) (Hword a), matIdWord (n a) 1)).2)
    (step := fun p Y => matHenselStepWord p.1.1 p.1.2 p.2 Y)
    hpar hw hinit2 hstep2 hbound2 (fun a i _ => by
      cases i with
      | zero =>
        simp only [Function.iterate_zero, id_eq, encBits_apply, matLiftMod2Word,
          Cslib.Matrix.length_buildBinary, le_refl]
      | succ i =>
        rw [Function.iterate_succ_apply']
        simp only [encBits_apply, matHenselStepWord, Cslib.Matrix.mulBinary,
          Cslib.Matrix.length_buildBinary, le_refl])

end PolyTime

end Cslib.Crypto.LWE.Trapdoor
