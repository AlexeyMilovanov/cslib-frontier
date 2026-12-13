/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.Matrix.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time access to binary matrix words

Rows and columns are supplied at runtime in unary. Entries are decoded from arbitrary raw words,
padding missing bits with `false`. The result uses binary natural encoding, so no conversion to a
unary value is required.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.matrixBinaryEntry`: uniform entry access with
  computed dimensions, indices and input word.
* `Turing.MultiTapeTM.ComputableInPolyTime.matrixBinaryRowDot`: row-by-row modular-ready raw
  dot product across two binary-encoded matrices.
* `Turing.MultiTapeTM.ComputableInPolyTime.matrixBuildBinary`,
  `Turing.MultiTapeTM.ComputableInPolyTime.matrixAddBinary`,
  `Turing.MultiTapeTM.ComputableInPolyTime.matrixMulBinary`: uniform polynomial-time row-major
  binary matrix construction, addition, and multiplication.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- Read a fixed-width matrix entry from an arbitrary computed word. Dimensions and indices
are efficient unary values; the entry is returned in binary. -/
@[fun_prop]
theorem matrixBinaryEntry {α : Type} {input : α ↪ List Bool}
    {cols width row col : α → ℕ} {word : α → List Bool}
    (_hcols : ComputableInPolyTime cols input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hword : ComputableInPolyTime word input encBits)
    (_hrow : ComputableInPolyTime row input encUnary)
    (_hcol : ComputableInPolyTime col input encUnary) :
    ComputableInPolyTime
      (fun a => Cslib.Matrix.binaryEntry (cols a) (width a) (word a) (row a) (col a))
      input encNat :=
  bitsToNat.comp (bitsRowWithInput hwidth (by fun_prop) hword)

/-- Compute the raw natural dot product across `count a` columns between row `rowA a` starting
at `colOffsetA a` in one binary-encoded matrix and row `rowB a` in another. -/
@[fun_prop]
theorem matrixBinaryRowDot {α : Type} {input : α ↪ List Bool}
    {colsA colsB width rowA colOffsetA rowB count : α → ℕ}
    {wordA wordB : α → List Bool}
    (hcolsA : ComputableInPolyTime colsA input encUnary)
    (hcolsB : ComputableInPolyTime colsB input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hwordA : ComputableInPolyTime wordA input encBits)
    (hwordB : ComputableInPolyTime wordB input encBits)
    (hrowA : ComputableInPolyTime rowA input encUnary)
    (hcolOffsetA : ComputableInPolyTime colOffsetA input encUnary)
    (hrowB : ComputableInPolyTime rowB input encUnary)
    (hcount : ComputableInPolyTime count input encUnary) :
    ComputableInPolyTime
      (fun a => ((List.range (count a)).map fun j =>
        Cslib.Matrix.binaryEntry (colsA a) (width a) (wordA a) (rowA a) (j + colOffsetA a) *
          Cslib.Matrix.binaryEntry (colsB a) (width a) (wordB a) (rowB a) j).sum)
      input encNat := by
  polytime

/-- Building a `rows × cols` binary matrix word of width `w` is computable in polynomial time
whenever dimensions and width are unary polynomial-time and the entry callback is binary
polynomial-time. -/
@[fun_prop]
theorem matrixBuildBinary {α : Type} {input : α ↪ List Bool}
    {rows cols w : α → ℕ} {entry : α → ℕ → ℕ → ℕ}
    (hrows : ComputableInPolyTime rows input encUnary)
    (hcols : ComputableInPolyTime cols input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hentry : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => entry p.1.1 p.1.2 p.2)
      (encProd (encProd input encUnary) encUnary) encNat) :
    ComputableInPolyTime (fun a => Cslib.Matrix.buildBinary (rows a) (cols a) (w a) (entry a))
      input encBits := by
  unfold Cslib.Matrix.buildBinary
  exact flatMapToBitsWithInput
    (unary_range' hrows)
    (flatMapToBitsWithInput
      (unary_range' (by polytime))
      (bitsLow (by polytime) hentry))

/-- `Cslib.Matrix.addBinary` is computable in polynomial time for unary dimensions and word
inputs. -/
@[fun_prop]
theorem matrixAddBinary {α : Type} {input : α ↪ List Bool}
    {rows cols w : α → ℕ} {A B : α → List Bool}
    (hrows : ComputableInPolyTime rows input encUnary)
    (hcols : ComputableInPolyTime cols input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hA : ComputableInPolyTime A input encBits) (hB : ComputableInPolyTime B input encBits) :
    ComputableInPolyTime (fun a => Cslib.Matrix.addBinary (rows a) (cols a) (w a) (A a) (B a))
      input encBits :=
  matrixBuildBinary hrows hcols hw (by polytime)

/-- `Cslib.Matrix.mulBinary` is computable in polynomial time for unary dimensions and word
inputs. -/
@[fun_prop]
theorem matrixMulBinary {α : Type} {input : α ↪ List Bool}
    {rows mid cols w : α → ℕ} {A B : α → List Bool}
    (hrows : ComputableInPolyTime rows input encUnary)
    (hmid : ComputableInPolyTime mid input encUnary)
    (hcols : ComputableInPolyTime cols input encUnary)
    (hw : ComputableInPolyTime w input encUnary)
    (hA : ComputableInPolyTime A input encBits) (hB : ComputableInPolyTime B input encBits) :
    ComputableInPolyTime
      (fun a => Cslib.Matrix.mulBinary (rows a) (mid a) (cols a) (w a) (A a) (B a))
      input encBits :=
  matrixBuildBinary hrows hcols hw <|
    binary_sum.comp <|
      mapWithInput (encA := encUnary) (encB := encNat)
        (unary_range' (hmid.comp ((fst _ _).comp (fst _ _))))
        (by polytime)

end Turing.MultiTapeTM.ComputableInPolyTime
