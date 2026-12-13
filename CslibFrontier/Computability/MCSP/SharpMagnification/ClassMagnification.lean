/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.MCSP.SharpMagnification
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import CslibFrontier.Computability.Complexity.Classes.Padding
import CslibFrontier.Computability.MCSP.SharpMagnification.PolylogSharpHash
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime

/-!
# Conditional complexity consequences of sharp hashes

A step after CLY22 (not that theorem). The class implications require a verifier
for the hashed slices and a probabilistic circuit lower bound. The fixed-length
construction supplies neither hypothesis. The explicit endpoints remain open (#14011).

Exponential padding occurs only in the pullback to NEXP. For a fixed polynomial
bound the NP argument uses the actual length of an arbitrary suffix, possibly empty.
The last two results use the fixed-length polylogarithmic-seed construction directly.
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.Circuits Cslib.MCSP.Restrictions Cslib.BitString Turing.MultiTapeTM
open scoped NNReal

/-- Hardwiring a framed prefix `u` and suffix `w` around `ℓ` input bits (`delimit (u ++ y) ++ w`)
adds at most two De Morgan gates compared to the slice at length
`2 * (u.length + ℓ) + 1 + w.length`. -/
private theorem complexity_slice_hardwire_delimit_le (L : Language Bool) (u w : List Bool) {ℓ : ℕ}
    {g : BitString ℓ → Bool}
    (hg : ∀ y : BitString ℓ, g y = true ↔ Cslib.Encoding.delimit (u ++ List.ofFn y) ++ w ∈ L) :
    complexity Boolean.interpretation (single g) ≤
      complexity Boolean.interpretation (single (L.slice (2 * (u.length + ℓ) + 1 + w.length))) +
        2 := by
  let frame := Boolean.frameWiring (u.length + ℓ) w.length
  let fixSuffix := Boolean.appendInputs (n := u.length + ℓ) w.get
  let fixPrefix := Boolean.prependInputs (n := ℓ) u.get
  let wire := fun j => (frame j).elim (fun i => (fixSuffix i).elim fixPrefix Sum.inr) Sum.inr
  have heq : g = fun y => L.slice (2 * (u.length + ℓ) + 1 + w.length)
      (Boolean.substitute wire y) := by
    funext y
    rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, hg]
    simp only [wire, frame, fixPrefix, fixSuffix, Boolean.substitute_bind,
      Boolean.substitute_prependInputs, Boolean.substitute_appendInputs,
      Boolean.ofFn_substitute_frameWiring, List.ofFn_fin_append, List.ofFn_get]
  rw [heq]
  exact Boolean.complexity_substitute_le _ _


section ExponentialPadding

variable {B : Set (List Bool)} (hB : B ∈ Complexity.NP encBits)
    {padExp : ℕ → ℕ} (hpad : ComputableInPolyTime padExp encUnary encUnary)
    (hle : ∀ m, m ≤ padExp m)
    (hard : ∀ c : ℕ, ∃ (n ℓ sizeH S p : ℕ) (ε : ℝ≥0)
      (H : AlmostUniversalHashB2 n ℓ sizeH ε) (f : BitString n → Bool)
      (pre : H.seed → List Bool),
      (acceptingTables f).card ≤ S ∧
      (∀ v, (pre v).length = p) ∧
      (∀ v (y : BitString ℓ), hashedImage f H v y = true ↔
        Encoding.delimit (pre v ++ List.ofFn y) ++
          List.replicate (2 ^ padExp (p + ℓ)) true ∈ B) ∧
      ∀ P : ProbabilisticB2Circuit n (sizeH + (c * (p + ℓ + 1) ^ c + 2)),
        ¬ ComputesWithOneSidedError P f ((S : ℝ) * (ε : ℝ)))

include hB hpad hle hard in
/-- A step after CLY22 (not that theorem). If a single padded NP language realizes
hashed images with the indicated hardness for every polynomial, then NEXP has no
polynomial circuit bound. The required uniform realization remains open (#14011). -/
theorem not_NEXP_subset_PPoly_of_uniformSharpHash_hard :
    ¬ (Complexity.NEXP encBits ⊆ Boolean.PPolyOn encBits) := by
  intro hSub
  let A := (fun a : List Bool =>
    Encoding.delimit a ++ List.replicate (2 ^ padExp a.length) true) ⁻¹' B
  have ha : A ∈ Complexity.NEXP encBits :=
    Complexity.preimage_pad_mem_NEXP (enc := encBits) hB hpad hle
  obtain ⟨c, hSize⟩ := Boolean.mem_PPoly_iff_exists_mem_SIZE.mp
    (Boolean.mem_PPolyOn_encBits_iff.mp (hSub ha))
  obtain ⟨n, ℓ, sizeH, S, p, ε, H, f, pre, hs, hp, agrees, hhard⟩ := hard c
  obtain ⟨v, hgt⟩ := exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H hs hhard
  have hUpper := Boolean.complexity_le_of_append_take (A : Language Bool) (pre v)
    (le_refl ℓ) (f := hashedImage f H v) fun y => by
      rw [List.take_of_length_le (by simp)]
      change _ ↔ Encoding.delimit (pre v ++ List.ofFn y) ++
        List.replicate (2 ^ padExp (pre v ++ List.ofFn y).length) true ∈ B
      rw [List.length_append, List.length_ofFn, hp]
      exact agrees v y
  rw [hp] at hUpper
  exact hgt.not_ge (hUpper.trans (Nat.add_le_add_right (hSize (p + ℓ)) 2))

end ExponentialPadding

/-- A step after CLY22 (not that theorem). For an NP language realizing the hashed
slices with a fixed suffix, hardness at the actual framed input length rules out
the stated size bound. There is no lower bound on the padding length. The explicit
family and the verifier are still needed for the asymptotic result (#14011). -/
theorem not_NP_subset_SIZE_pow_of_uniformSharpHash_hard {n ℓ sizeH S p : ℕ} {ε : ℝ≥0}
    (H : AlmostUniversalHashB2 n ℓ sizeH ε) {f : BitString n → Bool}
    (hs : (acceptingTables f).card ≤ S) (pre : H.seed → List Bool)
    (hp : ∀ v, (pre v).length = p) (suffix : List Bool)
    {B : Set (List Bool)} (hB : B ∈ Complexity.NP encBits)
    (agrees : ∀ v (y : BitString ℓ), hashedImage f H v y = true ↔
      Encoding.delimit (pre v ++ List.ofFn y) ++ suffix ∈ B)
    (C k : ℕ) (hHard :
      let M := 2 * (p + ℓ) + 1 + suffix.length
      ∀ P : ProbabilisticB2Circuit n (sizeH + (C * (M + 1) ^ k + 2)),
        ¬ ComputesWithOneSidedError P f ((S : ℝ) * (ε : ℝ))) :
    ¬ ∀ A ∈ Complexity.NP encBits,
      (A : Language Bool) ∈ Boolean.SIZE (fun m => C * (m + 1) ^ k) := by
  intro hAll
  obtain ⟨v, hgt⟩ := exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H hs hHard
  have hUpper := complexity_slice_hardwire_delimit_le (B : Language Bool) (pre v) suffix (agrees v)
  rw [hp] at hUpper
  exact hgt.not_ge (hUpper.trans (Nat.add_le_add_right (hAll B hB _) 2))

/-- A step after CLY22 (not that theorem). At one length, assuming one-sided hardness,
a sparse function yields a hard hashed image with a short seed. The explicit uniform
construction remains open (#14011). -/
theorem exists_hard_hashedImage_polylogSeed_sharp {n S sizeD : ℕ} (hn : 32768 ≤ Nat.log 2 n)
    {f : BitString n → Bool} (hSparse : (acceptingTables f).card ≤ S)
    (hHard :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      let ℓ : ℕ := L ^ 2 / (1280 * LL)
      ∀ P : ProbabilisticB2Circuit n (2 * n + n / (32 * LL) + 1 + sizeD),
        ¬ ComputesWithOneSidedError P f ((S : ℝ) * (5 * Real.exp (-(ℓ : ℝ) / 20480)))) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (1280 * LL)
    5 * Real.exp (-(ℓ : ℝ) / 20480) < 1 ∧
    ∃ (H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨5 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩),
      @Fintype.card H.seed H.fintype ≤ 2 ^ (4 * L ^ 7) ∧
      ∃ v : H.seed, sizeD < complexity Boolean.interpretation (single (hashedImage f H v)) := by
  intro L LL ℓ
  obtain ⟨herr, H, hSeed⟩ := exists_polylogSharpHashB2_logSq hn
  exact ⟨herr, H, hSeed, exists_seed_deMorgan_complexity_gt_of_hard_probabilisticB2 H hSparse hHard⟩


/-- A step after CLY22 (not that theorem). A fixed-length obstruction with sufficiently
small collision error gives a hard hashed target. Uniformity remains open (#14011). -/
theorem exists_hard_hashedObstruction_polylogSeed_sharp {n sizeD : ℕ} (hn : 32768 ≤ Nat.log 2 n)
    {S : Finset (BitString n)} {target : BitString n → Bool}
    (hObs :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      IsB2Obstruction (2 * n + n / (32 * LL) + 1 + sizeD) S target)
    (hEps :
      let L : ℕ := Nat.log 2 n
      let LL : ℕ := Nat.log 2 L
      let ℓ : ℕ := L ^ 2 / (1280 * LL)
      ((S.card * (S.card - 1) : ℕ) : ℝ) * (5 * Real.exp (-(ℓ : ℝ) / 20480)) < 1) :
    let L : ℕ := Nat.log 2 n
    let LL : ℕ := Nat.log 2 L
    let ℓ : ℕ := L ^ 2 / (1280 * LL)
    5 * Real.exp (-(ℓ : ℝ) / 20480) < 1 ∧
    ∃ (H : AlmostUniversalHashB2 n ℓ (2 * n + n / (32 * LL) + 1)
        ⟨5 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩),
      @Fintype.card H.seed H.fintype ≤ 2 ^ (4 * L ^ 7) ∧
      ∃ v : H.seed,
        sizeD < complexity (fullInterpretation (k := 2))
            (single (hashedObstructionTarget S target H v)) ∧
        sizeD < complexity Boolean.interpretation
            (single (hashedObstructionTarget S target H v)) := by
  intro L LL ℓ
  obtain ⟨herr, H, hSeed⟩ := exists_polylogSharpHashB2_logSq hn
  exact ⟨herr, H, hSeed, exists_seed_hashedObstruction_hard H hObs hEps⟩

end Cslib.MCSP.SharpMagnification
