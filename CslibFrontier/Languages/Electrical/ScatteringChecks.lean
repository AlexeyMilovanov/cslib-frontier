/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.Scattering
public import CslibFrontier.Algorithms.LinearAlgebra.HermitianLDL
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2

/-!
# Passivity, gain and reciprocity of scattering data at a point, with witnesses

A measured scattering matrix `S` at one frequency is **passive** there when `1 - Sᴴ S` is
positive semidefinite. This file gives that condition its physical meaning and checks it exactly
on data with Gaussian-rational entries (`ℚ(i)`, Mathlib's `QuadraticAlgebra ℚ (-1) 0`, as an `RI`
Touchstone file lists them), with a witness when it fails. The matrix facts and the checker it
uses are general and live in `Cslib.LinearAlgebra` (`HermitianLDL.lean`).

## Meaning

* `1 - Sᴴ S ⪰ 0` iff `‖S v‖ ≤ ‖v‖` for every incident wave `v`, and more generally
  `c 1 - Sᴴ S ⪰ 0` iff `‖S v‖² ≤ c ‖v‖²` and `Sᴴ S - c 1 ⪰ 0` iff `c ‖v‖² ≤ ‖S v‖²`
  (`Cslib.LinearAlgebra.posSemidef_one_sub_iff`, `Cslib.LinearAlgebra.posSemidef_smul_one_sub_iff`,
  `Cslib.LinearAlgebra.posSemidef_sub_smul_one_iff`).
* For a real reference impedance `z0 > 0`, `1 - Sᴴ S ⪰ 0` iff every port behaviour `(V, I)`
  that `S` describes (`Cslib.Electrical.SatisfiesScattering`) absorbs nonnegative power,
  `Re (Iᴴ V) ≥ 0` (`Cslib.Electrical.posSemidef_one_sub_iff_re_nonneg`). The proof is the
  identity `‖V + z0 I‖² - ‖V - z0 I‖² = 4 z0 Re (Iᴴ V)` and the fact that every incident wave is
  that of some `(V, I)` satisfying `S`. (`Re (Iᴴ V)` is twice the time-average power for peak
  phasors; only its sign matters here.)

## Checks over `ℚ(i)`

Each check is the exact verdict `Cslib.LinearAlgebra.hermVerdict` on a Hermitian matrix built
from `S` (`pass`, `fail v` with a checked witness, or `undecided`):

* **passivity**, `Cslib.Electrical.passivityVerdict S`, the verdict on `1 - Sᴴ S`: `pass`
  gives `‖S v‖ ≤ ‖v‖` for all `v` (`Cslib.Electrical.norm_mulVec_le_of_passivityVerdict`), and
  `fail v`, or a witness supplied by the caller, a vector with `‖v‖ < ‖S v‖`
  (`Cslib.Electrical.norm_lt_of_passivityWitness`);
* **gain bounds**, `Cslib.Electrical.gainLeVerdict c S` and `gainGeVerdict c S`, the verdicts on
  `c 1 - Sᴴ S` and `Sᴴ S - c 1`, for losslessness within a tolerance:
  `(1 - ε) ‖v‖² ≤ ‖S v‖² ≤ (1 + ε) ‖v‖²` (exact losslessness `Sᴴ S = 1` is decided directly);
* **reciprocity within `ε`**, `‖S i j - S j i‖ ≤ ε` for all `i, j`, checked on the squared
  norms; `Cslib.Electrical.nonReciprocalPairs ε S` lists the pairs `i < j` that violate it
  (`Cslib.Electrical.norm_sub_le_of_nonReciprocalPairs_eq_nil`,
  `Cslib.Electrical.lt_norm_sub_of_mem_nonReciprocalPairs`). With `ε = 0` this is `S = Sᵀ`.

**What a point check says.** Each verdict concerns the listed frequency only. A file can be
passive at every listed point and the device not passive between them, or fail at a point
because of measurement error.

## Main definitions

* `Cslib.Electrical.passivityVerdict`, `Cslib.Electrical.gainLeVerdict`,
  `Cslib.Electrical.gainGeVerdict`, `Cslib.Electrical.nonReciprocalPairs`.

## Main results

* `Cslib.Electrical.posSemidef_one_sub_iff_re_nonneg`.
* `Cslib.Electrical.norm_mulVec_le_of_passivityVerdict`,
  `Cslib.Electrical.norm_lt_of_passivityWitness`, and the gain and reciprocity versions.

## References

Reciprocity as `S = Sᵀ` is
[D. M. Pozar, *Microwave Engineering*, 4th ed., Wiley, 2012][Pozar2012], (4.48) (p. 182), and
losslessness `Sᴴ S = 1` is his (4.51) (p. 182, written `Sᵗ S* = 1`), both for equal port
impedances normalized to `1`. Pozar does not state passivity as `1 - Sᴴ S ⪰ 0`; it is proved
here from the power balance identity, which is his (4.49) (p. 182), and (4.59) (p. 185) for one
port. The proofs and the witness construction here do not follow a source.
-/

public section

open Matrix Complex Cslib.LinearAlgebra
open scoped ComplexOrder

namespace Cslib.Electrical

/-! ### Meaning over `ℂ` -/

section Complex

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Passivity is power absorption.** For a real reference impedance `z0 > 0`,
`1 - Sᴴ S ⪰ 0` iff every port behaviour `(V, I)` satisfying `S` (currents into the ports)
absorbs nonnegative power, `Re (Iᴴ V) ≥ 0`. -/
theorem posSemidef_one_sub_iff_re_nonneg {z0 : ℝ} (hz0 : 0 < z0) (S : Matrix n n ℂ) :
    (1 - Sᴴ * S).PosSemidef ↔
      ∀ V I : n → ℂ, SatisfiesScattering (z0 : ℂ) S V I → 0 ≤ (star I ⬝ᵥ V).re := by
  have h1 := posSemidef_smul_one_sub_iff 1 S
  rw [show ((1 : ℝ) : ℂ) • (1 : Matrix n n ℂ) = 1 by simp] at h1
  simp only [one_mul] at h1
  rw [h1]
  constructor
  · intro h V I hS
    have e := EuclideanSpace.norm_add_smul_sq_sub_norm_sub_smul_sq z0 V I
    rw [SatisfiesScattering] at hS
    rw [hS] at e
    have := h (V + (z0 : ℂ) • I)
    nlinarith
  · intro h v
    obtain ⟨V, I, ha, hb⟩ := exists_add_smul_eq_sub_smul_eq (ofReal_ne_zero.2 hz0.ne') S v
    have hP := h V I (by rw [SatisfiesScattering, ha, hb])
    have e := EuclideanSpace.norm_add_smul_sq_sub_norm_sub_smul_sq z0 V I
    rw [ha, hb] at e
    nlinarith

end Complex

/-! ### Passivity, gain and reciprocity over `ℚ(i)` -/

/-- The Gaussian rationals `ℚ(i)`. -/
local notation "ℚi" => QuadraticAlgebra ℚ (-1) 0

variable {n : ℕ} {S : Matrix (Fin n) (Fin n) ℚi}

/-- The verdict on **passivity** `1 - Sᴴ S ⪰ 0`. -/
@[expose] def passivityVerdict (S : Matrix (Fin n) (Fin n) ℚi) : PointVerdict :=
  hermVerdict (1 - Sᴴ * S)

/-- The verdict on the **gain bound** `c 1 - Sᴴ S ⪰ 0`, i.e. `‖S v‖² ≤ c ‖v‖²`. -/
@[expose] def gainLeVerdict (c : ℚ) (S : Matrix (Fin n) (Fin n) ℚi) : PointVerdict :=
  hermVerdict (c • 1 - Sᴴ * S)

/-- The verdict on the **gain bound** `Sᴴ S - c 1 ⪰ 0`, i.e. `c ‖v‖² ≤ ‖S v‖²`. -/
@[expose] def gainGeVerdict (c : ℚ) (S : Matrix (Fin n) (Fin n) ℚi) : PointVerdict :=
  hermVerdict (Sᴴ * S - c • 1)

private theorem map_smul_one_sub (c : ℚ) :
    ((c • 1 - Sᴴ * S : Matrix (Fin n) (Fin n) ℚi)).map toComplex =
      (((c : ℝ) : ℂ)) • 1 - (S.map toComplex)ᴴ * S.map toComplex := by
  rw [conjTranspose_map_toComplex, ← AlgHom.mapMatrix_apply, map_sub, map_smul, map_one,
    map_mul, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply]
  congr 1
  ext i j
  simp [Rat.smul_def]

private theorem map_sub_smul_one (c : ℚ) :
    ((Sᴴ * S - c • 1 : Matrix (Fin n) (Fin n) ℚi)).map toComplex =
      (S.map toComplex)ᴴ * S.map toComplex - (((c : ℝ) : ℂ)) • 1 := by
  rw [← neg_sub, Matrix.map_neg _ (map_neg toComplex), map_smul_one_sub, neg_sub]

/-- **`pass` on passivity**: the image `S'` of `S` in `ℂ` has `1 - S'ᴴ S' ⪰ 0`, i.e.
`‖S' v‖ ≤ ‖v‖` for every `v`. -/
theorem norm_mulVec_le_of_passivityVerdict (h : passivityVerdict S = .pass) :
    (1 - (S.map toComplex)ᴴ * S.map toComplex).PosSemidef ∧
      ∀ v : Fin n → ℂ,
        ‖WithLp.toLp 2 (S.map toComplex *ᵥ v)‖ ≤ ‖WithLp.toLp 2 v‖ := by
  have hP := posSemidef_of_hermVerdict_eq_pass (H := 1 - Sᴴ * S) h
  have e := map_smul_one_sub (S := S) 1
  simp only [one_smul, Rat.cast_one, ofReal_one] at e
  rw [e] at hP
  exact ⟨hP, (posSemidef_one_sub_iff _).1 hP⟩

/-- **A passivity witness**: a vector `v` accepted by the witness check for `1 - Sᴴ S` (from a
`fail` verdict, `hermWitnessCheck_of_hermVerdict_eq_fail`, or supplied by the caller) is
amplified, `‖v‖ < ‖S' v‖`, so `S'` is not passive. -/
theorem norm_lt_of_passivityWitness {v : List ℚi} (h : hermWitnessCheck (1 - Sᴴ * S) v = true) :
    ‖WithLp.toLp 2 ((⇑toComplex ∘ gaussVec (n := n) v))‖ <
        ‖WithLp.toLp 2 (S.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))‖ ∧
      ¬ (1 - (S.map toComplex)ᴴ * S.map toComplex).PosSemidef := by
  have hf := re_lt_zero_of_hermWitnessCheck h
  have e := map_smul_one_sub (S := S) 1
  simp only [one_smul, Rat.cast_one, ofReal_one] at e
  rw [e] at hf
  refine ⟨?_, hf.2⟩
  have hq := star_dotProduct_smul_one_sub_mulVec 1 (S.map toComplex)
    (⇑toComplex ∘ gaussVec (n := n) v)
  rw [ofReal_one, one_smul] at hq
  have h1 := hf.1
  rw [hq, ofReal_re, one_mul, sub_neg] at h1
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- **A failing point has an amplified vector.** -/
theorem exists_norm_lt_of_passivityVerdict (h : (passivityVerdict S).isFail = true) :
    ∃ v : Fin n → ℂ, ‖WithLp.toLp 2 v‖ < ‖WithLp.toLp 2 (S.map toComplex *ᵥ v)‖ := by
  cases hv : passivityVerdict S with
  | fail v => exact ⟨_, (norm_lt_of_passivityWitness
      (hermWitnessCheck_of_hermVerdict_eq_fail hv)).1⟩
  | pass => rw [hv] at h; cases h
  | undecided => rw [hv] at h; cases h

/-- **`pass` on an upper gain bound**: `‖S' v‖² ≤ c ‖v‖²` for every `v`. -/
theorem sq_norm_mulVec_le_of_gainLeVerdict {c : ℚ} (h : gainLeVerdict c S = .pass) :
    ∀ v : Fin n → ℂ,
      ‖WithLp.toLp 2 (S.map toComplex *ᵥ v)‖ ^ 2 ≤ c * ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hP := posSemidef_of_hermVerdict_eq_pass (H := c • 1 - Sᴴ * S) h
  rw [map_smul_one_sub] at hP
  exact (posSemidef_smul_one_sub_iff _ _).1 hP

/-- **An upper-gain witness** (for `c 1 - Sᴴ S`) has `c ‖v‖² < ‖S' v‖²`. -/
theorem lt_sq_norm_of_gainLeWitness {c : ℚ} {v : List ℚi}
    (h : hermWitnessCheck (c • 1 - Sᴴ * S) v = true) :
    c * ‖WithLp.toLp 2 ((⇑toComplex ∘ gaussVec (n := n) v))‖ ^ 2 <
      ‖WithLp.toLp 2 (S.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))‖ ^ 2 := by
  have hf := (re_lt_zero_of_hermWitnessCheck h).1
  rw [map_smul_one_sub, star_dotProduct_smul_one_sub_mulVec, ofReal_re] at hf
  linarith

/-- **`pass` on a lower gain bound**: `c ‖v‖² ≤ ‖S' v‖²` for every `v`. -/
theorem le_sq_norm_mulVec_of_gainGeVerdict {c : ℚ} (h : gainGeVerdict c S = .pass) :
    ∀ v : Fin n → ℂ,
      c * ‖WithLp.toLp 2 v‖ ^ 2 ≤ ‖WithLp.toLp 2 (S.map toComplex *ᵥ v)‖ ^ 2 := by
  have hP := posSemidef_of_hermVerdict_eq_pass (H := Sᴴ * S - c • 1) h
  rw [map_sub_smul_one] at hP
  exact (posSemidef_sub_smul_one_iff _ _).1 hP

/-- **A lower-gain witness** (for `Sᴴ S - c 1`) has `‖S' v‖² < c ‖v‖²`. -/
theorem sq_norm_lt_of_gainGeWitness {c : ℚ} {v : List ℚi}
    (h : hermWitnessCheck (Sᴴ * S - c • 1) v = true) :
    ‖WithLp.toLp 2 (S.map toComplex *ᵥ (⇑toComplex ∘ gaussVec (n := n) v))‖ ^ 2 <
      c * ‖WithLp.toLp 2 ((⇑toComplex ∘ gaussVec (n := n) v))‖ ^ 2 := by
  have hf := (re_lt_zero_of_hermWitnessCheck h).1
  rw [map_sub_smul_one, ← neg_sub, neg_mulVec, dotProduct_neg,
    star_dotProduct_smul_one_sub_mulVec, neg_re, ofReal_re] at hf
  linarith

/-- The pairs `i < j` with `‖S i j - S j i‖ > |ε|`, decided on squared norms (so `> ε` for
`ε ≥ 0`). -/
@[expose] def nonReciprocalPairs (ε : ℚ) (S : Matrix (Fin n) (Fin n) ℚi) :
    List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).filter fun j =>
    decide (i < j) && decide (ε ^ 2 < QuadraticAlgebra.norm (S i j - S j i))).map (i, ·)

private theorem norm_toComplex_sub (i j : Fin n) :
    ‖S.map toComplex i j - S.map toComplex j i‖ ^ 2 =
      ((QuadraticAlgebra.norm (S i j - S j i) : ℚ) : ℝ) := by
  rw [Complex.sq_norm, map_apply, map_apply, ← map_sub, normSq_toComplex]

/-- **Reciprocity within `ε`**: if no pair violates it, `‖S' i j - S' j i‖ ≤ ε` for all `i, j`
(for `ε = 0`, `S'ᵀ = S'`). -/
theorem norm_sub_le_of_nonReciprocalPairs_eq_nil {ε : ℚ} (hε : 0 ≤ ε)
    (h : nonReciprocalPairs ε S = []) (i j : Fin n) :
    ‖S.map toComplex i j - S.map toComplex j i‖ ≤ ε := by
  have key : ∀ i j : Fin n, i < j → ‖S.map toComplex i j - S.map toComplex j i‖ ≤ ε := by
    intro i j hij
    have hn : ¬ ε ^ 2 < QuadraticAlgebra.norm (S i j - S j i) := by
      intro hlt
      have : (i, j) ∈ nonReciprocalPairs ε S := by
        simp only [nonReciprocalPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
          List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, true_and]
        exact ⟨i, j, ⟨hij, hlt⟩, rfl⟩
      rw [h] at this
      simp at this
    rw [← sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hε), norm_toComplex_sub]
    exact_mod_cast not_lt.1 hn
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key i j hij
  · simpa using (show (0 : ℝ) ≤ ε by exact_mod_cast hε)
  · rw [← norm_neg, neg_sub]
    exact key j i hij

/-- **A listed pair violates reciprocity within `ε`**, indeed within `|ε|`. -/
theorem lt_norm_sub_of_mem_nonReciprocalPairs {ε : ℚ} {i j : Fin n}
    (h : (i, j) ∈ nonReciprocalPairs ε S) :
    |(ε : ℝ)| < ‖S.map toComplex i j - S.map toComplex j i‖ := by
  simp only [nonReciprocalPairs, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq, true_and, Prod.mk.injEq] at h
  obtain ⟨i', j', ⟨-, hlt⟩, rfl, rfl⟩ := h
  refine abs_lt_of_sq_lt_sq ?_ (norm_nonneg _)
  rw [norm_toComplex_sub]
  exact_mod_cast hlt

end Cslib.Electrical
