/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringPrefix
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import Mathlib.Algebra.BigOperators.Fin

/-!
# Kernel-checked minimal polynomials and linear complexities of binary sequences

A periodic sequence over `𝔽₂ = ZMod 2` with period `N` is given by its period word `w`: term `n`
is bit `n % N` of `w` (`Cslib.LinearRecurringSeq.periodicSeq`). A claimed minimal polynomial is a
binary polynomial code `m` (`Cslib.polyOfCode`), of degree `d = m.log2`.

A certificate `Cslib.LinearRecurringSeq.PeriodicMinpolyCert` carries `N`, `w`, `m` and the rows
of a `d × d` matrix `G` over `𝔽₂`, as codes. Its check (`PeriodicMinpolyCert.check`) tests two
things on the first `2N` terms, with bit operations that `decide +kernel` evaluates quickly:

* `m` annihilates the first `N` windows of the sequence, so it annihilates the whole sequence
  (`Cslib.LinearRecurringSeq.aeval_shift_eq_zero_of_periodic`);
* `G` is a left inverse of the `d × d` Hankel matrix `(u (j + k))`, so no polynomial of lower
  degree annihilates the sequence (`Cslib.LinearRecurringSeq.minpoly_eq_of_hankel`).

Then `m` is the minimal polynomial and `d` the linear complexity
(`Cslib.LinearRecurringSeq.PeriodicMinpolyCert.minpoly_eq`). The certificate is produced by an
untrusted tool, for example the Berlekamp–Massey algorithm for `m` and Gaussian elimination for
`G` [Lidl and Niederreiter, Ch. 8, §6][LidlNiederreiter1997]; the check does not trust it. The
check is complete: every periodic sequence has a certificate that it accepts
(`Cslib.LinearRecurringSeq.PeriodicMinpolyCert.check_complete`), since the Hankel matrix of the
size of the linear complexity is invertible (`Cslib.LinearRecurringSeq.det_hankel_ne_zero`).

A certificate `Cslib.LinearRecurringSeq.PrefixLinearComplexityCert` does the same for the first
`n` terms of a binary sequence (the bits of a word): a generator `m` of degree `d` with
`2d ≤ n + 1` and a left inverse of the `d × d` Hankel matrix show that the first `n` terms have
linear complexity `d` (`PrefixLinearComplexityCert.prefixLinearComplexity_eq`). A certificate
exists whenever twice that linear complexity is at most `n + 1`
(`PrefixLinearComplexityCert.check_complete`), the same bound.

## Certificates or the verified algorithm

The same linear complexities can be computed with no certificate by the verified Berlekamp–Massey
algorithm of `CslibFrontier.Foundations.Algebra.Polynomial.BerlekampMassey`, run by the kernel on
the first `2N` terms (`Cslib.LinearRecurringSeq.berlekampMassey_eq_minpoly_of_periodic`). The
certificate route is preferable for long sequences: on the period-`127` test sequences the
certificate checks take 0.08–0.2 s in the kernel against 1.2–3.4 s for the algorithm on `254`
terms, since the check reads the period word with bit operations while the algorithm works on a
list of field elements. The algorithm is preferable when no external tool should be trusted to
produce data, for short sequences (on the first `28` terms of the test sum it takes 0.05 s against
0.11 s for the prefix certificate check), and over fields other than `𝔽₂`.

## Main definitions

* `Cslib.LinearRecurringSeq.periodicSeq`: the periodic binary sequence with a given period word.
* `Cslib.LinearRecurringSeq.dotCode`: the inner product over `𝔽₂` of the low bits of two codes.
* `Cslib.LinearRecurringSeq.bitSeq`: the binary sequence of the bits of a word.
* `Cslib.LinearRecurringSeq.windowsCheck`, `Cslib.LinearRecurringSeq.hankelCheck`: the two bit
  checks, that a polynomial code annihilates the first windows of `bitSeq w` and that rows of
  codes are a left inverse of its Hankel matrix.
* `Cslib.LinearRecurringSeq.PeriodicMinpolyCert`: a minimal-polynomial certificate, and its
  check.
* `Cslib.LinearRecurringSeq.PrefixLinearComplexityCert`: a certificate for the linear complexity
  of a finite prefix, and its check.

## Main results

* `Cslib.LinearRecurringSeq.periodicSeq_add`: periodic sequences add by `xor` of their words.
* `Cslib.LinearRecurringSeq.PeriodicMinpolyCert.minpoly_eq`,
  `Cslib.LinearRecurringSeq.PeriodicMinpolyCert.linearComplexity_eq`: soundness of the check.
* `Cslib.LinearRecurringSeq.PeriodicMinpolyCert.check_complete`: completeness of the check.
* `Cslib.LinearRecurringSeq.PrefixLinearComplexityCert.prefixLinearComplexity_eq`,
  `Cslib.LinearRecurringSeq.PrefixLinearComplexityCert.check_complete`: soundness and
  completeness of the prefix check.

## References

* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed., Ch. 8.
-/

public section

namespace Cslib.LinearRecurringSeq

open Polynomial
open Cslib.BitString (bitEquiv)

/-- The periodic binary sequence with period `N` and period word `w`: term `n` is bit `n % N` of
`w`. For `N = 0`, `n % 0 = n`, so term `n` is bit `n` of `w`. -/
@[expose] def periodicSeq (N w : ℕ) : ℕ → ZMod 2 := fun n => bitEquiv.symm (w.testBit (n % N))

theorem periodicSeq_periodic (N w : ℕ) : Function.Periodic (periodicSeq N w) N := fun n => by
  rw [periodicSeq, periodicSeq, Nat.add_mod_right]

/-- Periodic sequences with one period add by `xor` of their period words. -/
theorem periodicSeq_add (N a b : ℕ) :
    periodicSeq N a + periodicSeq N b = periodicSeq N (a ^^^ b) := funext fun n => by
  rw [Pi.add_apply, periodicSeq, periodicSeq, periodicSeq, Nat.testBit_xor, ← map_add,
    Bool.add_eq_xor]

/-- The inner product over `𝔽₂` of the low `d` bits of `a` and `b`, by structural recursion so
that the kernel evaluates it. -/
@[expose] def dotCode : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | d + 1, a, b => (a.testBit 0 && b.testBit 0) ^^ dotCode d (a / 2) (b / 2)

/-- `dotCode d a b` is `∑_{j < d} aⱼ bⱼ` in `𝔽₂`. -/
theorem bitEquiv_symm_dotCode (d a b : ℕ) :
    bitEquiv.symm (dotCode d a b) =
      ∑ j ∈ Finset.range d, bitEquiv.symm (a.testBit j) * bitEquiv.symm (b.testBit j) := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih =>
    simp only [dotCode, Finset.sum_range_succ', Nat.testBit_succ, ← ih]
    generalize a.testBit 0 = x
    generalize b.testBit 0 = y
    generalize dotCode d (a / 2) (b / 2) = z
    cases x <;> cases y <;> cases z <;> rfl

/-- Bits below `2N` of a word `w < 2 ^ N` followed by a copy of itself. -/
private theorem testBit_or_shiftLeft {N w i : ℕ} (hw : w < 2 ^ N) (hi : i < 2 * N) :
    (w ||| w <<< N).testBit i = w.testBit (i % N) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h : i < N
  · rw [Nat.mod_eq_of_lt h]
    simp [h]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right two_pos (by omega))),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    simp [show N ≤ i by omega]

theorem natDegree_polyOfCode_eq_log2 {m : ℕ} (hm : m ≠ 0) : (polyOfCode m).natDegree = m.log2 := by
  rw [natDegree_polyOfCode hm, Nat.log2_eq_log_two]

/-! ### Checks on the bits of a word -/

/-- The binary sequence whose term `n` is bit `n` of `w`. -/
@[expose] def bitSeq (w : ℕ) : ℕ → ZMod 2 := fun n => bitEquiv.symm (w.testBit n)

/-- The periodic sequence agrees with the bits of two copies of its word on the first `2N`
terms. -/
private theorem periodicSeq_eq_bitSeq {N w i : ℕ} (hw : w < 2 ^ N) (hi : i < 2 * N) :
    periodicSeq N w i = bitSeq (w ||| w <<< N) i := by
  rw [periodicSeq, bitSeq, testBit_or_shiftLeft hw hi]

/-- Term `j` of `aeval shift (polyOfCode m) (bitSeq w)` is an inner product of bits. -/
private theorem aeval_polyOfCode_bitSeq {m : ℕ} (hm : m ≠ 0) (w j : ℕ) :
    aeval shift (polyOfCode m) (bitSeq w) j =
      bitEquiv.symm (dotCode (m.log2 + 1) m (w >>> j)) := by
  rw [aeval_shift_apply, natDegree_polyOfCode_eq_log2 hm, bitEquiv_symm_dotCode]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_polyOfCode, Nat.testBit_shiftRight]
  rfl

/-- The windows check: the polynomial with code `m` annihilates the windows of `bitSeq w` at
`0, …, k - 1`. -/
@[expose] def windowsCheck (m w k : ℕ) : Bool :=
  (List.range k).all fun j => !dotCode (m.log2 + 1) m (w >>> j)

theorem windowsCheck_iff {m w k : ℕ} (hm : m ≠ 0) :
    windowsCheck m w k = true ↔ ∀ j < k, aeval shift (polyOfCode m) (bitSeq w) j = 0 := by
  simp only [windowsCheck, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    aeval_polyOfCode_bitSeq hm]
  refine forall₂_congr fun j _ => ?_
  rw [← Cslib.BitString.bitEquiv_symm_false, bitEquiv.symm.injective.eq_iff]

/-- The `d × d` matrix over `𝔽₂` whose row `i` has the bits of `rows[i]` (or `0` past the end of
the list). -/
private def rowsMatrix (d : ℕ) (rows : List ℕ) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j => bitEquiv.symm ((rows.getD i 0).testBit j)

/-- Every matrix over `𝔽₂` is given by rows of codes. -/
private theorem exists_rowsMatrix_eq {d : ℕ} (G : Matrix (Fin d) (Fin d) (ZMod 2)) :
    ∃ rows, rowsMatrix d rows = G := by
  choose r hr using fun i : Fin d => polyOfCode_surjective (∑ j : Fin d, C (G i j) * X ^ (j : ℕ))
  refine ⟨List.ofFn r, ?_⟩
  ext i j
  have := congrArg (fun p : (ZMod 2)[X] => p.coeff j) (hr i)
  simpa [rowsMatrix, coeff_polyOfCode, finsetSum_coeff, coeff_C_mul_X_pow,
    Fin.val_inj] using this

private theorem rowsMatrix_mul_hankel_apply (d : ℕ) (rows : List ℕ) (w : ℕ) (i k : Fin d) :
    (rowsMatrix d rows * hankel (bitSeq w) d) i k =
      bitEquiv.symm (dotCode d (rows.getD i 0) (w >>> (k : ℕ))) := by
  rw [Matrix.mul_apply, bitEquiv_symm_dotCode, ← Fin.sum_univ_eq_sum_range
    (fun j => bitEquiv.symm ((rows.getD i 0).testBit j) *
      bitEquiv.symm ((w >>> (k : ℕ)).testBit j)) d]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.testBit_shiftRight, Nat.add_comm (k : ℕ)]
  rfl

/-- The Hankel check: the rows are a left inverse of the `d × d` Hankel matrix of `bitSeq w`. -/
@[expose] def hankelCheck (d : ℕ) (rows : List ℕ) (w : ℕ) : Bool :=
  (List.range d).all fun i => (List.range d).all fun k =>
    dotCode d (rows.getD i 0) (w >>> k) == decide (i = k)

private theorem hankelCheck_iff {d : ℕ} {rows : List ℕ} {w : ℕ} :
    hankelCheck d rows w = true ↔ rowsMatrix d rows * hankel (bitSeq w) d = 1 := by
  simp only [hankelCheck, List.all_eq_true, List.mem_range, beq_iff_eq]
  rw [← Matrix.ext_iff]
  constructor
  · intro h i k
    rw [rowsMatrix_mul_hankel_apply, h i i.isLt k k.isLt, Matrix.one_apply]
    by_cases hik : i = k
    · simp [hik]
    · simp [hik, Fin.val_injective.ne hik]
  · intro h i hi k hk
    have := h ⟨i, hi⟩ ⟨k, hk⟩
    rw [rowsMatrix_mul_hankel_apply, Matrix.one_apply] at this
    apply bitEquiv.symm.injective
    rw [this]
    by_cases hik : i = k
    · simp [hik]
    · simp [hik, Fin.ext_iff]

/-! ### Periodic sequences -/

/-- **A minimal-polynomial certificate** for a periodic binary sequence. -/
structure PeriodicMinpolyCert where
  /-- The period `N`. -/
  period : ℕ
  /-- The period word: term `n` of the sequence is bit `n % N`. -/
  word : ℕ
  /-- The code of the claimed minimal polynomial. -/
  poly : ℕ
  /-- The rows of a left inverse of the Hankel matrix, as codes (bit `j` of row `i` is entry
  `(i, j)`). -/
  rows : List ℕ

namespace PeriodicMinpolyCert

/-- The sequence that the certificate is about. -/
abbrev seq (c : PeriodicMinpolyCert) : ℕ → ZMod 2 := periodicSeq c.period c.word

/-- **The check**: the period is positive, the word fits in it, the polynomial is nonzero of
degree `d ≤ N`, it annihilates the windows at `0, …, N - 1`, and the rows are a left inverse of
the `d × d` Hankel matrix. Both tests read the first `2N` terms of the sequence from the bits
of the doubled word `w₂ = w ||| w <<< N`. -/
@[expose] def check (c : PeriodicMinpolyCert) : Bool :=
  let w₂ := c.word ||| c.word <<< c.period
  decide (0 < c.period) && decide (c.word < 2 ^ c.period) && decide (c.poly ≠ 0) &&
    decide (c.poly.log2 ≤ c.period) && windowsCheck c.poly w₂ c.period &&
    hankelCheck c.poly.log2 c.rows w₂

/-- On a period `N ≥ d`, the windows and the `d × d` Hankel matrix of the sequence are those of
the bits of two periods. -/
private theorem transfer {N w : ℕ} (hw : w < 2 ^ N) {p : (ZMod 2)[X]} (hd : p.natDegree ≤ N) :
    (∀ j < N, aeval shift p (periodicSeq N w) j = aeval shift p (bitSeq (w ||| w <<< N)) j) ∧
      hankel (periodicSeq N w) p.natDegree = hankel (bitSeq (w ||| w <<< N)) p.natDegree :=
  ⟨fun _ _ => aeval_shift_apply_congr fun _ _ => periodicSeq_eq_bitSeq hw (by omega),
    hankel_congr fun _ _ => periodicSeq_eq_bitSeq hw (by omega)⟩

/-- **Soundness of the check**: the claimed polynomial is the minimal polynomial. -/
theorem minpoly_eq {c : PeriodicMinpolyCert} (h : c.check = true) :
    minpoly c.seq = polyOfCode c.poly := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hN, hw⟩, hp⟩, hd⟩, hrec⟩, hhank⟩ := h
  have hdeg := natDegree_polyOfCode_eq_log2 hp
  obtain ⟨hT₁, hT₂⟩ := transfer hw (hdeg ▸ hd : (polyOfCode c.poly).natDegree ≤ c.period)
  rw [windowsCheck_iff hp] at hrec
  rw [hankelCheck_iff, ← hdeg, ← hT₂] at hhank
  refine (minpoly_eq_iff_hankel (monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hp).1)).2
    ⟨?_, _, hhank⟩
  exact aeval_shift_eq_zero_of_periodic hN (periodicSeq_periodic _ _) fun n hn =>
    (hT₁ n hn).trans (hrec n hn)

/-- **Soundness of the check**: the linear complexity is the degree `m.log2` of the claimed
polynomial. -/
theorem linearComplexity_eq {c : PeriodicMinpolyCert} (h : c.check = true) :
    linearComplexity c.seq = c.poly.log2 := by
  rw [linearComplexity, minpoly_eq h, natDegree_polyOfCode_eq_log2]
  intro h0
  simp [check, h0] at h

/-- **Completeness of the check**: every periodic binary sequence, given by a period `N > 0` and
a word `w < 2 ^ N`, has a certificate that the check accepts, with its minimal polynomial as the
claimed polynomial and the rows of a left inverse of its Hankel matrix
(`Cslib.LinearRecurringSeq.det_hankel_ne_zero`). -/
theorem check_complete {N w : ℕ} (hN : 0 < N) (hw : w < 2 ^ N) :
    ∃ poly rows, polyOfCode poly = minpoly (periodicSeq N w) ∧
      (⟨N, w, poly, rows⟩ : PeriodicMinpolyCert).check = true := by
  have hper := periodicSeq_periodic N w
  have h0 := minpoly_ne_zero_of_periodic hN hper
  obtain ⟨poly, hpoly⟩ := polyOfCode_surjective (minpoly (periodicSeq N w))
  have hp : poly ≠ 0 := by
    rintro rfl
    exact h0 (by rw [← hpoly, polyOfCode_zero])
  have hdeg := natDegree_polyOfCode_eq_log2 hp
  have hd : (polyOfCode poly).natDegree ≤ N := by
    rw [hpoly]
    refine (natDegree_le_of_dvd (minpoly_dvd_X_pow_sub_one hper)
      (X_pow_sub_C_ne_zero hN 1)).trans ((natDegree_sub_le _ _).trans ?_)
    simp
  obtain ⟨hT₁, hT₂⟩ := transfer hw hd
  obtain ⟨hmu, hG⟩ := (minpoly_eq_iff_hankel
    (monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hp).1)).1 hpoly.symm
  rw [hT₂, hdeg] at hG
  obtain ⟨G, hG⟩ := hG
  obtain ⟨rows, rfl⟩ := exists_rowsMatrix_eq G
  refine ⟨poly, rows, hpoly, ?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨hN, hw⟩, hp⟩, hdeg ▸ hd⟩, (windowsCheck_iff hp).2 fun j hj => ?_⟩,
    hankelCheck_iff.2 hG⟩
  rw [← hT₁ j hj, hmu]
  rfl

end PeriodicMinpolyCert

/-! ### Finite prefixes -/

/-- **A certificate for the linear complexity of a finite binary sequence**: the first `n` terms
of `bitSeq w`, a claimed generator of least degree, and the rows of a left inverse of the Hankel
matrix of its degree. -/
structure PrefixLinearComplexityCert where
  /-- The length `n` of the prefix. -/
  length : ℕ
  /-- The word: term `j < n` of the sequence is bit `j`. -/
  word : ℕ
  /-- The code of the claimed generator. -/
  poly : ℕ
  /-- The rows of a left inverse of the Hankel matrix, as codes (bit `j` of row `i` is entry
  `(i, j)`). -/
  rows : List ℕ

namespace PrefixLinearComplexityCert

/-- **The check**: the polynomial is nonzero of degree `d` with `2d ≤ n + 1`, it generates the
first `n` terms (it annihilates the windows at `0, …, n - d - 1`), and the rows are a left
inverse of the `d × d` Hankel matrix, which uses the terms before `2d - 1`. -/
@[expose] def check (c : PrefixLinearComplexityCert) : Bool :=
  decide (c.poly ≠ 0) && decide (2 * c.poly.log2 ≤ c.length + 1) &&
    windowsCheck c.poly c.word (c.length - c.poly.log2) && hankelCheck c.poly.log2 c.rows c.word

/-- **Soundness of the check**: the first `n` terms have linear complexity `m.log2`. -/
theorem prefixLinearComplexity_eq {c : PrefixLinearComplexityCert} (h : c.check = true) :
    prefixLinearComplexity c.length (bitSeq c.word) = c.poly.log2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hn⟩, hrec⟩, hhank⟩ := h
  have hdeg := natDegree_polyOfCode_eq_log2 hp
  rw [windowsCheck_iff hp] at hrec
  rw [hankelCheck_iff, ← hdeg] at hhank
  rw [← hdeg]
  exact prefixLinearComplexity_eq_of_hankel
    ⟨monic_of_ne_zero (polyOfCode_ne_zero_and_natDegree hp).1, fun j hj => hrec j (by omega)⟩
    (by omega) hhank

/-- **Completeness of the check**: when twice the linear complexity of the first `n` terms of
`bitSeq w` is at most `n + 1`, the bound that the check tests, a certificate for them exists. -/
theorem check_complete {n w : ℕ} (hn : 2 * prefixLinearComplexity n (bitSeq w) ≤ n + 1) :
    ∃ poly rows, (⟨n, w, poly, rows⟩ : PrefixLinearComplexityCert).check = true := by
  obtain ⟨m, hm, hmd, hG⟩ := exists_hankel_of_prefixLinearComplexity hn
  obtain ⟨poly, rfl⟩ := polyOfCode_surjective m
  have hp : poly ≠ 0 := by
    rintro rfl
    exact hm.1.ne_zero polyOfCode_zero
  have hdeg := natDegree_polyOfCode_eq_log2 hp
  rw [hdeg] at hG
  obtain ⟨G, hG⟩ := hG
  obtain ⟨rows, rfl⟩ := exists_rowsMatrix_eq G
  refine ⟨poly, rows, ?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hp, by omega⟩, (windowsCheck_iff hp).2 fun j hj => hm.2 j (by omega)⟩,
    hankelCheck_iff.2 hG⟩

end PrefixLinearComplexityCert

end Cslib.LinearRecurringSeq
