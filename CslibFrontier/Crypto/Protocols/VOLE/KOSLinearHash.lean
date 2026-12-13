/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.KOSExtractor
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.HashFamily.Matrix
import CslibFrontier.Probability.HashFamily.Transport
import CslibFrontier.Probability.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full-randomness linear KOS universal hashes and extractor bounds

Instantiates the abstract KOS affine-line consistency extractor
(`CslibFrontier.Crypto.Protocols.VOLE.KOSExtractor`) on generic full-randomness `F`-linear
inner-product and random-matrix hash families over arbitrary finite fields `F`, plus concrete
`Cslib.BinaryField w` (`w ≠ 0`) response-graph endpoints:

* **Unmasked inner-product core `kosDotHash`** (`x ↦ ∑ i, chi i * x i`) and its `k`-row extension
  `kosMultiDotHash` (`x ↦ fun r => ∑ i, chi r i * x i`), proved `|F|⁻¹`- and
  `(|F| ^ k)⁻¹`-Δ-universal via `Cslib.Probability.uniformOfFintype_map_linearComb` and
  `Cslib.Probability.isDeltaUniversalHash_mulVec`.
* **Masked `F`-linear KOS hashes `kosLinearHash` and `kosMultiLinearHash`** adding an unhashed
  blinding tail `(x, xMask) ↦ core chi x + xMask`, proved `|F|⁻¹`- and `(|F| ^ k)⁻¹`-universal via
  `Cslib.Probability.IsDeltaUniversalHash.isUniversalHash_add_tail`.
* **Extractor failure bounds**: generic response-graph and general-list instantiations of
  `toOuterMeasure_kosExtract_graph_failure_le` and `toOuterMeasure_kosExtract_failure_le`, plus
  `BinaryField w` (`w ≠ 0`) response-graph endpoints with inline non-vacuity witnesses at
  `w = 128` and `w = 256` showing `0 < failureProb ≤ bound < 1`.

## Scope

These hashes sample a full uniformly random seed vector `chi : Fin m → F` or matrix
`chi : Fin k → Fin m → F` and output `1` or `k` field elements, in the style of
[KellerOrsiniScholl2015]. They instantiate the abstract `IsUniversalHash` steps of
[BaumEtAl2026FAEST], §10.6 (Lemma 10.26 and Corollary 10.27, pp. 97–99, formalized in
`KOSExtractor.lean`), **not** FAEST v3.0's concrete compact-key two-branch polynomial `VOLEHash`
(`CslibFrontier.Crypto.Protocols.FAEST.VoleHash` and `VoleHashExt`), whose concrete extractor
endpoints remain open under #4987.

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.kosDotHash`, `Cslib.Crypto.Protocols.VOLE.kosMultiDotHash`: unmasked
  single-output and `k`-output `F`-linear inner-product hash cores.
* `Cslib.Crypto.Protocols.VOLE.kosLinearHash`, `Cslib.Crypto.Protocols.VOLE.kosMultiLinearHash`:
  masked single-output and `k`-output `F`-linear KOS hashes.

## Main results

* `Cslib.Crypto.Protocols.VOLE.kosDotHash_isDeltaUniversalHash`,
  `Cslib.Crypto.Protocols.VOLE.kosLinearHash_isUniversalHash`,
  `Cslib.Crypto.Protocols.VOLE.kosMultiDotHash_isDeltaUniversalHash`,
  `Cslib.Crypto.Protocols.VOLE.kosMultiLinearHash_isUniversalHash`: `|F|⁻¹` and `(|F| ^ k)⁻¹`
  Δ-universality and universality over arbitrary finite fields `F`.
* `Cslib.Crypto.Protocols.VOLE.kosLinearHash_graph_failure_le`,
  `Cslib.Crypto.Protocols.VOLE.kosLinearHash_failure_le`,
  `Cslib.Crypto.Protocols.VOLE.kosMultiLinearHash_graph_failure_le`: generic KOS extractor failure
  bounds over any finite field `F`.
* `Cslib.Crypto.Protocols.VOLE.kosLinearHash_binaryField_graph_failure_le`,
  `Cslib.Crypto.Protocols.VOLE.kosMultiLinearHash_binaryField_graph_failure_le`: concrete
  `BinaryField w` (`w ≠ 0`) response-graph extractor failure bounds.

## References

* [C. Baum et al., *FAEST v3: Algorithm Specifications*][BaumEtAl2026FAEST], version 3.0,
  Section 10.6 (Lemma 10.26 and Corollary 10.27, pp. 97–99; abstract extractor step only).
* [M. Keller, E. Orsini, P. Scholl, *Actively Secure OT Extension with Optimal
  Overhead*][KellerOrsiniScholl2015] (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Probability
open scoped BigOperators ENNReal

/-! ### Generic full-randomness linear KOS hash families -/

section GenericKOS

variable {F : Type*}

/-- Unmasked `F`-linear inner-product hash `x ↦ ∑ i, chi i * x i`. -/
@[expose] def kosDotHash [CommRing F] {m : ℕ} (chi : Fin m → F) : (Fin m → F) →ₗ[F] F where
  toFun x := ∑ i : Fin m, chi i * x i
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Masked single-output `F`-linear KOS hash `(x, xMask) ↦ (∑ i, chi i * x i) + xMask`. -/
@[expose] def kosLinearHash [CommRing F] {m : ℕ} (chi : Fin m → F) :
    ((Fin m → F) × F) →ₗ[F] F where
  toFun z := kosDotHash chi z.1 + z.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply, mul_add]

/-- Defining formula for `kosLinearHash`. -/
@[simp] theorem kosLinearHash_apply [CommRing F] {m : ℕ} (chi : Fin m → F)
    (x : Fin m → F) (xMask : F) :
    kosLinearHash chi (x, xMask) = (∑ i : Fin m, chi i * x i) + xMask := rfl

/-- Unmasked `k`-row `F`-linear inner-product hash `x ↦ (r ↦ ∑ i, chi r i * x i)`. -/
@[expose] def kosMultiDotHash [CommRing F] {k m : ℕ} (chi : Fin k → Fin m → F) :
    (Fin m → F) →ₗ[F] (Fin k → F) where
  toFun x r := kosDotHash (chi r) x
  map_add' x y := funext fun r => map_add (kosDotHash (chi r)) x y
  map_smul' c x := funext fun r => map_smul (kosDotHash (chi r)) c x

/-- Multi-output `k`-row masked `F`-linear KOS hash:
`r ↦ (∑ i, chi r i * x i) + xMask r`. -/
@[expose] def kosMultiLinearHash [CommRing F] {k m : ℕ} (chi : Fin k → Fin m → F) :
    ((Fin m → F) × (Fin k → F)) →ₗ[F] (Fin k → F) where
  toFun z := kosMultiDotHash chi z.1 + z.2
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]

/-- Defining formula for `kosMultiLinearHash`. -/
@[simp] theorem kosMultiLinearHash_apply [CommRing F] {k m : ℕ} (chi : Fin k → Fin m → F)
    (x : Fin m → F) (xMask : Fin k → F) (r : Fin k) :
    kosMultiLinearHash chi (x, xMask) r = (∑ i : Fin m, chi r i * x i) + xMask r := rfl

variable [Field F] [Fintype F]

/-- The unmasked inner-product hash `kosDotHash` is `|F|⁻¹`-Δ-universal over uniform seeds. -/
theorem kosDotHash_isDeltaUniversalHash (m : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (Fin m → F))
      (fun chi x => kosDotHash chi x) (Fintype.card F : ℝ≥0∞)⁻¹ := by
  refine IsDeltaUniversalHash.of_map_sub_eq_uniform fun x x' hne => ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (sub_ne_zero.mpr hne)
  have hfun : (fun chi : Fin m → F => kosDotHash chi x - kosDotHash chi x') =
      fun chi => ∑ i : Fin m, chi i * (x - x') i := funext fun chi => by
    rw [← map_sub (kosDotHash chi)]
    rfl
  rw [hfun]
  exact uniformOfFintype_map_linearComb hi₀

/-- `kosLinearHash` is `|F|⁻¹`-universal under a uniform full-length seed `chi : Fin m → F`. -/
theorem kosLinearHash_isUniversalHash (m : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (Fin m → F))
      (fun chi z => kosLinearHash chi z) (Fintype.card F : ℝ≥0∞)⁻¹ :=
  (kosDotHash_isDeltaUniversalHash m).isUniversalHash_add_tail

/-- The unmasked `k`-row hash `kosMultiDotHash` is `(|F| ^ k)⁻¹`-Δ-universal over a uniform
`k × m` matrix seed, directly from `isDeltaUniversalHash_mulVec`. -/
theorem kosMultiDotHash_isDeltaUniversalHash (k m : ℕ) :
    IsDeltaUniversalHash (PMF.uniformOfFintype (Fin k → Fin m → F))
      (fun chi x => kosMultiDotHash chi x) ((Fintype.card F : ℝ≥0∞) ^ k)⁻¹ := by
  intro x x' hne d
  have h := isDeltaUniversalHash_mulVec (ι := Fin k) (κ := Fin m) (F := F) x x' hne d
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    ← PMF.uniformOfFintype_map_equiv
      (Matrix.of : (Fin k → Fin m → F) ≃ Matrix (Fin k) (Fin m) F),
    PMF.toOuterMeasure_map_apply] at h
  exact h

/-- `kosMultiLinearHash` is `(|F| ^ k)⁻¹`-universal over a uniform `k × m` matrix seed. -/
theorem kosMultiLinearHash_isUniversalHash (k m : ℕ) :
    IsUniversalHash (PMF.uniformOfFintype (Fin k → Fin m → F))
      (fun chi z => kosMultiLinearHash chi z) ((Fintype.card F : ℝ≥0∞) ^ k)⁻¹ :=
  (kosMultiDotHash_isDeltaUniversalHash k m).isUniversalHash_add_tail

/-- Instantiates the abstract response-graph KOS extractor bound
(`toOuterMeasure_kosExtract_graph_failure_le`) on the full-randomness inner-product hash
`kosLinearHash` (not FAEST v3.0's compact-key `VOLEHash`). -/
theorem kosLinearHash_graph_failure_le [DecidableEq F] {m : ℕ}
    {responses : List (F × ((Fin m → F) × F))} (hgraph : IsResponseGraph responses) :
    (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
      {chi | ∃ (target : KOSLine F) (p : F × ((Fin m → F) × F)),
        p ∈ responses ∧ kosLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosLinearHash chi) responses target).eval p.1 ≠ p.2} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ * (responses.length.choose 3 : ℝ≥0∞) :=
  toOuterMeasure_kosExtract_graph_failure_le
    (H := fun chi : Fin m → F => kosLinearHash chi) (kosLinearHash_isUniversalHash m) hgraph

/-- Instantiates the abstract general-list KOS extractor bound
(`toOuterMeasure_kosExtract_failure_le`) on the full-randomness inner-product hash `kosLinearHash`
(not FAEST v3.0's compact-key `VOLEHash`). -/
theorem kosLinearHash_failure_le [DecidableEq F] {m : ℕ}
    (responses : List (F × ((Fin m → F) × F))) :
    (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
      {chi | ∃ (target : KOSLine F) (p : F × ((Fin m → F) × F)),
        p ∈ responses ∧ kosLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosLinearHash chi) responses target).eval p.1 ≠ p.2} ≤
      (Fintype.card F : ℝ≥0∞)⁻¹ *
        ((responses.length.choose 2 : ℝ≥0∞) + (responses.length.choose 3 : ℝ≥0∞)) :=
  toOuterMeasure_kosExtract_failure_le
    (H := fun chi : Fin m → F => kosLinearHash chi) (kosLinearHash_isUniversalHash m) responses

/-- Instantiates the abstract response-graph KOS extractor bound
(`toOuterMeasure_kosExtract_graph_failure_le`) on the full-randomness `k`-row matrix hash
`kosMultiLinearHash` (not FAEST v3.0's compact-key `VOLEHash`). -/
theorem kosMultiLinearHash_graph_failure_le [DecidableEq F] {k m : ℕ}
    {responses : List (F × ((Fin m → F) × (Fin k → F)))} (hgraph : IsResponseGraph responses) :
    (PMF.uniformOfFintype (Fin k → Fin m → F)).toOuterMeasure
      {chi | ∃ (target : KOSLine (Fin k → F)) (p : F × ((Fin m → F) × (Fin k → F))),
        p ∈ responses ∧ kosMultiLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosMultiLinearHash chi) responses target).eval p.1 ≠ p.2} ≤
      ((Fintype.card F : ℝ≥0∞) ^ k)⁻¹ * (responses.length.choose 3 : ℝ≥0∞) :=
  toOuterMeasure_kosExtract_graph_failure_le
    (H := fun chi : Fin k → Fin m → F => kosMultiLinearHash chi)
    (kosMultiLinearHash_isUniversalHash k m) hgraph

end GenericKOS

/-! ### Concrete `BinaryField w` response-graph endpoints -/

section ConcreteBinaryField

/-- Response-graph KOS extractor failure bound for the full-randomness inner-product hash
`kosLinearHash` over `BinaryField w` (`w ≠ 0`): at most `2⁻ʷ * choose(|S|, 3)` (not FAEST v3.0's
compact-key `VOLEHash`). -/
theorem kosLinearHash_binaryField_graph_failure_le {w : ℕ} (hw : w ≠ 0) {m : ℕ}
    {responses : List (BinaryField w × ((Fin m → BinaryField w) × BinaryField w))}
    (hgraph : IsResponseGraph responses) :
    (PMF.uniformOfFintype (Fin m → BinaryField w)).toOuterMeasure
      {chi | ∃ (target : KOSLine (BinaryField w))
        (p : BinaryField w × ((Fin m → BinaryField w) × BinaryField w)),
        p ∈ responses ∧ kosLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosLinearHash chi) responses target).eval p.1 ≠ p.2} ≤
      ((2 : ℝ≥0∞) ^ w)⁻¹ * (responses.length.choose 3 : ℝ≥0∞) := by
  simpa only [BinaryField.card hw, Nat.cast_pow, Nat.cast_ofNat] using
    kosLinearHash_graph_failure_le (F := BinaryField w) hgraph

/-- Response-graph KOS extractor failure bound for the full-randomness `k`-row matrix hash
`kosMultiLinearHash` over `BinaryField w` (`w ≠ 0`): at most `2 ^ (-(w * k)) * choose(|S|, 3)`
(not FAEST v3.0's compact-key `VOLEHash`). -/
theorem kosMultiLinearHash_binaryField_graph_failure_le {w : ℕ} (hw : w ≠ 0) {k m : ℕ}
    {responses : List (BinaryField w × ((Fin m → BinaryField w) × (Fin k → BinaryField w)))}
    (hgraph : IsResponseGraph responses) :
    (PMF.uniformOfFintype (Fin k → Fin m → BinaryField w)).toOuterMeasure
      {chi | ∃ (target : KOSLine (Fin k → BinaryField w))
        (p : BinaryField w × ((Fin m → BinaryField w) × (Fin k → BinaryField w))),
        p ∈ responses ∧ kosMultiLinearHash chi p.2 = target.eval p.1 ∧
          (kosExtract (kosMultiLinearHash chi) responses target).eval p.1 ≠ p.2} ≤
      ((2 : ℝ≥0∞) ^ (w * k))⁻¹ * (responses.length.choose 3 : ℝ≥0∞) := by
  simpa only [BinaryField.card hw, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul] using
    kosMultiLinearHash_graph_failure_le (F := BinaryField w) hgraph

end ConcreteBinaryField

/-! ### Concrete non-vacuity witnesses -/

section NonVacuity

private def kosSampleGraph {F : Type} [Field F] (α : F) :
    List (F × ((Fin 1 → F) × F)) :=
  [(0, (fun _ => 1, 0)), (1, (fun _ => 1, 0)), (α, (fun _ => α, 0))]

private theorem kosSampleGraph_binaryField_nonvacuous {w : ℕ} (hw : 2 ≤ w) :
    ∃ α : BinaryField w,
      let resp := kosSampleGraph α
      let bound : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ w)⁻¹ * (resp.length.choose 3 : ℝ≥0∞)
      let prob : ℝ≥0∞ := (PMF.uniformOfFintype (Fin 1 → BinaryField w)).toOuterMeasure
        {chi | ∃ (target : KOSLine (BinaryField w))
          (p : BinaryField w × ((Fin 1 → BinaryField w) × BinaryField w)),
          p ∈ resp ∧ kosLinearHash chi p.2 = target.eval p.1 ∧
            (kosExtract (kosLinearHash chi) resp target).eval p.1 ≠ p.2}
      0 < prob ∧ prob ≤ bound ∧ bound < 1 := by
  have hw0 : w ≠ 0 := by omega
  have hcard : ({0, 1} : Finset (BinaryField w)).card <
      (Finset.univ : Finset (BinaryField w)).card := by
    rw [Finset.card_pair zero_ne_one, Finset.card_univ, BinaryField.card hw0]
    exact lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hw)
  obtain ⟨α, _, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hα
  obtain ⟨h0, h1⟩ := hα
  refine ⟨α, ?_⟩
  let resp := kosSampleGraph α
  have hgraph : IsResponseGraph resp := by
    apply IsResponseGraph.of_nodup_fst
    simp only [resp, kosSampleGraph, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨zero_ne_one, Ne.symm h0⟩, Ne.symm h1, not_false⟩
  refine ⟨lt_of_lt_of_le ?_ (MeasureTheory.measure_mono
      ((Set.singleton_subset_iff (a := (0 : Fin 1 → BinaryField w))).mpr ?_)),
    kosLinearHash_binaryField_graph_failure_le hw0 hgraph, ?_⟩
  · rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  · refine ⟨⟨0, 0⟩, ?_⟩
    by_contra! hall
    have hhash : ∀ p ∈ resp, kosLinearHash (0 : Fin 1 → BinaryField w) p.2 =
        (⟨0, 0⟩ : KOSLine (BinaryField w)).eval p.1 := by
      intro p hp
      simp only [resp, kosSampleGraph, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp only [kosLinearHash_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          KOSLine.eval, smul_zero]
    have he0 := hall (0, (fun _ => 1, 0)) (by simp [kosSampleGraph])
      (hhash _ (by simp [resp, kosSampleGraph]))
    have he1 := hall (1, (fun _ => 1, 0)) (by simp [kosSampleGraph])
      (hhash _ (by simp [resp, kosSampleGraph]))
    have he2 := hall (α, (fun _ => α, 0)) (by simp [kosSampleGraph])
      (hhash _ (by simp [resp, kosSampleGraph]))
    have hfst := congrFun (congrArg Prod.fst (kosAffineDefect_eq_zero_of_eval_eq he0 he1 he2)) 0
    simp only [kosAffineDefect, sub_zero, one_smul, sub_self, smul_zero,
      Prod.fst_sub, Pi.sub_apply, Prod.fst_zero, Pi.zero_apply, sub_eq_zero] at hfst
    exact h1 hfst
  · rw [show (resp.length.choose 3 : ℝ≥0∞) = 1 by
      change ((Nat.choose 3 3 : ℕ) : ℝ≥0∞) = 1
      norm_num, mul_one]
    exact ENNReal.inv_lt_one.mpr (one_lt_pow₀ (by norm_num) hw0)

-- Concrete non-vacuity witnesses at `w = 128` (`0 < prob ≤ 2⁻¹²⁸ < 1`) and `w = 256`
-- (`0 < prob ≤ 2⁻²⁵⁶ < 1`).
private example :
    ∃ α : BinaryField 128,
      let resp := kosSampleGraph α
      let prob : ℝ≥0∞ := (PMF.uniformOfFintype (Fin 1 → BinaryField 128)).toOuterMeasure
        {chi | ∃ (target : KOSLine (BinaryField 128))
          (p : BinaryField 128 × ((Fin 1 → BinaryField 128) × BinaryField 128)),
          p ∈ resp ∧ kosLinearHash chi p.2 = target.eval p.1 ∧
            (kosExtract (kosLinearHash chi) resp target).eval p.1 ≠ p.2}
      0 < prob ∧ prob ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹ * (resp.length.choose 3 : ℝ≥0∞) ∧
        ((2 : ℝ≥0∞) ^ 128)⁻¹ * (resp.length.choose 3 : ℝ≥0∞) < 1 :=
  kosSampleGraph_binaryField_nonvacuous (by decide)

private example :
    ∃ α : BinaryField 256,
      let resp := kosSampleGraph α
      let prob : ℝ≥0∞ := (PMF.uniformOfFintype (Fin 1 → BinaryField 256)).toOuterMeasure
        {chi | ∃ (target : KOSLine (BinaryField 256))
          (p : BinaryField 256 × ((Fin 1 → BinaryField 256) × BinaryField 256)),
          p ∈ resp ∧ kosLinearHash chi p.2 = target.eval p.1 ∧
            (kosExtract (kosLinearHash chi) resp target).eval p.1 ≠ p.2}
      0 < prob ∧ prob ≤ ((2 : ℝ≥0∞) ^ 256)⁻¹ * (resp.length.choose 3 : ℝ≥0∞) ∧
        ((2 : ℝ≥0∞) ^ 256)⁻¹ * (resp.length.choose 3 : ℝ≥0∞) < 1 :=
  kosSampleGraph_binaryField_nonvacuous (by decide)

end NonVacuity

end Cslib.Crypto.Protocols.VOLE
