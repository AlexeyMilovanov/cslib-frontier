/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.Restrictions
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Boolean.LinearHash
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import CslibFrontier.Probability.BitString.AffineHash.ThreeWise

/-!
# Adaptive witnesses for quadratic MCSP

We bound the cost of correcting a small set of truth-table entries by sharing address tests.
Averaging over affine probes then permits prescribed values at two free positions after
arbitrary pins. The witness construction is original to this development.

## Main results

* `Cslib.MCSP.AdaptiveWitnesses.exists_yes_agree_on_pins_and_pair`: parametric pin-and-pair
  YES completion for `mcspSquare m` under a subtraction-free shared-address gate budget.
* `Cslib.MCSP.AdaptiveWitnesses.exists_yes_agree_on_pins_and_pair_32`: any pair setting has a YES
  completion after at most 159 arbitrary pins at arity 32. The completions can differ outside the
  selected pair.
-/

public section

namespace Cslib.MCSP.AdaptiveWitnesses

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.MCSP.Restrictions
open scoped BigOperators

private def literals (n : ℕ) : Set (BooleanFunction n) :=
  inputs n ∪ Set.range fun i : Fin n => fun x : BitString n => !(x i)

private theorem synthesisLiterals (n : ℕ) : Synthesis interpretation (inputs n) (literals n) n := by
  have hn := Synthesis.family (I := interpretation) (s := inputs n)
    (fun i : Fin n => fun x : BitString n => !(x i)) (fun _ => 1)
    (fun i => (Synthesis.of_mem (I := interpretation) (s := inputs n) ⟨i, rfl⟩).not)
  have hu := (Synthesis.of_subset (I := interpretation) (s := inputs n) Set.Subset.rfl).union hn
  simpa [literals] using hu

private def blockMatch {n k : ℕ} (w : Fin k → Fin n) (a : BitString k) :
    BooleanFunction n :=
  fun x => decide ((x ∘ w) = a)

private theorem match_cons_iff {n k : ℕ} (w : Fin (k + 1) → Fin n)
    (a : BitString (k + 1)) (x : BitString n) :
    blockMatch w a x = true ↔
      x (w 0) = a 0 ∧ blockMatch (w ∘ Fin.succ) (Fin.tail a) x = true := by
  simp only [blockMatch, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨congrFun h 0, congrArg Fin.tail h⟩
  · rintro ⟨h0, ht⟩
    funext i
    refine Fin.cases h0 (fun j => congrFun ht j) i

private theorem literal_mem {n : ℕ} (i : Fin n) (b : Bool) :
    (fun x : BitString n => decide (x i = b)) ∈ literals n := by
  cases b
  · exact Or.inr ⟨i, funext fun x => by
      change (!(x i)) = decide (x i = false)
      cases x i <;> rfl⟩
  · exact Or.inl ⟨i, funext fun x => by
      change x i = decide (x i = true)
      cases x i <;> rfl⟩

private theorem synth_block_matches {n : ℕ} :
    ∀ (k : ℕ) (w : Fin (k + 1) → Fin n),
      Synthesis interpretation (literals n)
        (Set.range (blockMatch w)) (2 ^ (k + 2) - 4)
  | 0, w => by
    apply Synthesis.of_subset
    rintro _ ⟨a, rfl⟩
    have he (x : BitString n) : blockMatch w a x = decide (x (w 0) = a 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [blockMatch, decide_eq_true_eq]
      exact ⟨fun h => congrFun h 0, fun h => funext fun i =>
        (Fin.eq_zero i).symm ▸ h⟩
    rw [funext he]
    exact literal_mem (w 0) (a 0)
  | k + 1, w => by
    let S := literals n
    let tail := blockMatch (w ∘ Fin.succ)
    have hTail : Synthesis interpretation S (Set.range tail) (2 ^ (k + 2) - 4) :=
      synth_block_matches k (w ∘ Fin.succ)
    have hNext (a : BitString (k + 2)) :
        Synthesis interpretation (S ∪ Set.range tail) {blockMatch w a} 1 := by
      let literal : BooleanFunction n := fun x => decide (x (w 0) = a 0)
      have h0 : Synthesis interpretation (S ∪ Set.range tail) {literal} 0 :=
        Synthesis.of_mem (Or.inl (literal_mem (w 0) (a 0)))
      have h1 : Synthesis interpretation (S ∪ Set.range tail) {tail (Fin.tail a)} 0 :=
        Synthesis.of_mem (Or.inr ⟨_, rfl⟩)
      exact Synthesis.congr_iff (h0.and h1) (fun x => by
        simpa only [Bool.and_eq_true, literal, decide_eq_true_eq, tail]
          using (match_cons_iff w a x).symm)
    have hAll : Synthesis interpretation
        (S ∪ Set.range tail) (Set.range (blockMatch w)) (2 ^ (k + 2)) := by
      simpa only [Finset.sum_const, smul_eq_mul, Finset.card_univ, BitString.card, Nat.mul_one]
        using Synthesis.family (blockMatch w) (fun _ => 1) hNext
    apply (hTail.trans hAll).mono Set.Subset.rfl Set.Subset.rfl
    have hDouble : 2 ^ (k + 1 + 2) = 2 * (2 ^ (k + 2)) := by
      rw [show k + 1 + 2 = k + 2 + 1 by omega, pow_succ']
    rw [hDouble]
    have hPow : 4 ≤ 2 ^ (k + 2) :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 2 ≤ k + 2)
    omega

private theorem synth_nonempty_and {n : ℕ} {S : Set (BooleanFunction n)} :
    ∀ {k : ℕ} (f : Fin (k + 1) → BooleanFunction n), (∀ i, f i ∈ S) →
      Synthesis interpretation S {fun x => decide (∀ i, f i x = true)} k
  | 0, f, hf =>
    Synthesis.congr_iff (Synthesis.of_mem (hf 0)) (fun x => by
      simp only [decide_eq_true_eq]
      exact ⟨fun h i => (Fin.eq_zero i).symm ▸ h, fun h => h 0⟩)
  | k + 1, f, hf => by
    have h := (Synthesis.of_mem (hf 0)).and (synth_nonempty_and (f ∘ Fin.succ) (fun i => hf i.succ))
    have h' := Synthesis.congr_iff h (g := fun x => decide (∀ i, f i x = true)) (fun x => by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.forall_fin_succ, Function.comp_apply])
    simpa only [Nat.zero_add] using h'

variable {m b w : ℕ}

/-- The padded last block reuses input coordinates; all original coordinates
still occur among the block checks. -/
private def chunk (hb : 0 < m) (block : Fin (b + 1)) (offset : Fin (w + 1)) : Fin m :=
  ⟨(finProdFinEquiv (block, offset)).val % m, Nat.mod_lt _ hb⟩

private theorem chunk_surjective (hm : 0 < m) (hCover : m ≤ (b + 1) * (w + 1)) :
    Function.Surjective (fun p : Fin (b + 1) × Fin (w + 1) => chunk hm p.1 p.2) := by
  intro i
  let j : Fin ((b + 1) * (w + 1)) := ⟨i.val, i.isLt.trans_le hCover⟩
  obtain ⟨⟨block, offset⟩, he⟩ := finProdFinEquiv.surjective j
  refine ⟨(block, offset), Fin.ext ?_⟩
  simp only [chunk, he, j, Nat.mod_eq_of_lt i.isLt]

private def blockBank (hm : 0 < m) (block : Fin (b + 1)) : Set (BooleanFunction m) :=
  Set.range (blockMatch (chunk (w := w) hm block))

/-- Shared width-`w + 1` address checks. Each repair point uses `b` binary
AND gates and one OR in the disjunction. -/
private theorem pointIndicatorComplexity_le (hm : 0 < m) (hCover : m ≤ (b + 1) * (w + 1))
    (D : Finset (Fin (2 ^ m))) :
    complexity interpretation (single fun x : BitString m => decide (BitString.equivFin m x ∈ D)) ≤
      m + (b + 1) * (2 ^ (w + 2) - 4) + (b + 1) * D.card + 1 := by
  let S := literals m
  let B := ⋃ block : Fin (b + 1), blockBank (w := w) hm block
  have hs : Synthesis interpretation S B ((b + 1) * (2 ^ (w + 2) - 4)) := by
    have h := Synthesis.iUnion (blockBank (w := w) hm) (fun _ => 2 ^ (w + 2) - 4)
      (fun block : Fin (b + 1) => synth_block_matches w (chunk hm block))
    simpa only [B, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] using h
  let select (block : Fin (b + 1)) : Fin (w + 1) → Fin m := chunk hm block
  let test (u : Fin (2 ^ m)) (block : Fin (b + 1)) :=
    blockMatch (select block) ((BitString.equivFin m).symm u ∘ select block)
  let point (u : Fin (2 ^ m)) (x : BitString m) := decide (∀ block, test u block x = true)
  have hPoint (u : Fin (2 ^ m)) : Synthesis interpretation (S ∪ B) {point u} b := by
    apply synth_nonempty_and
    intro block
    exact Or.inr (Set.mem_iUnion.mpr ⟨block, ⟨_, rfl⟩⟩)
  have hv := Synthesis.exists_mem D point (fun _ => b) (fun u _ => hPoint u)
  have hSpec (x : BitString m) (u : Fin (2 ^ m)) :
      point u x = true ↔ BitString.equivFin m x = u := by
    simp only [point, test, blockMatch, decide_eq_true_eq, ← Equiv.eq_symm_apply]
    constructor
    · intro h
      funext i
      obtain ⟨⟨block, offset⟩, rfl⟩ := chunk_surjective hm hCover i
      exact congrFun (h block) offset
    · intros h block
      rw [h]
  have hv' := Synthesis.congr_iff hv
      (g := fun x => decide (BitString.equivFin m x ∈ D)) (fun x => by
    simp only [decide_eq_true_eq, hSpec]
    exact ⟨fun ⟨u, hu, he⟩ => he.symm ▸ hu, fun hu => ⟨_, hu, rfl⟩⟩)
  have hb := ((synthesisLiterals m).trans
    ((hs.trans hv').mono (by intro f hf; exact Or.inr hf) Set.Subset.rfl le_rfl)).complexity_le
  simpa only [Finset.sum_const, smul_eq_mul, Nat.mul_comm D.card (b + 1), Nat.add_assoc] using hb

private def probe {m : ℕ} (t : BitString (m + 1)) (z : BitString m) : Bool :=
  t ⬝ᵥ Fin.cons true z

private def probeTable {m : ℕ} (t : BitString (m + 1)) : BitString (2 ^ m) :=
  MCSP.truthTable m (probe t)

private def repair {m : ℕ} (P : Finset (Fin (2 ^ m))) (x : BitString (2 ^ m))
    (t : BitString (m + 1)) : BitString (2 ^ m) :=
  P.piecewise x (probeTable t)

private theorem repair_accepted {m b w budget : ℕ} (hm : 0 < m)
    (hCover : m ≤ (b + 1) * (w + 1))
    (hBudget : 5 * m + (b + 1) * 2 ^ (w + 2) + (b + 1) * budget + 6 ≤ m ^ 2 + 4 * (b + 1))
    (P : Finset (Fin (2 ^ m))) (x : BitString (2 ^ m))
    (t : BitString (m + 1)) (h : (P.filter fun i => probeTable t i ≠ x i).card ≤ budget) :
    mcspSquare m (repair P x t) = true := by
  let D := P.filter fun i => probeTable t i ≠ x i
  let mask : BooleanFunction m := fun z => decide (BitString.equivFin m z ∈ D)
  have hTable : MCSP.truthTable m (fun z => probe t z ^^ mask z) = repair P x t := by
    funext i
    rw [MCSP.truthTable_apply]
    have hIndex := (BitString.equivFin m).apply_symm_apply i
    simp only [mask, hIndex]
    change (probeTable t i ^^ decide (i ∈ D)) = P.piecewise x (probeTable t) i
    by_cases hi : i ∈ P
    · simp only [Finset.piecewise_eq_of_mem P x (probeTable t) hi, D, Finset.mem_filter,
        hi, true_and]
      cases ha : probeTable t i <;> cases hb : x i <;> decide
    · simp [D, Finset.piecewise, hi]
  rw [← hTable, mcspSquare_eq_true_iff, Equiv.symm_apply_apply]
  have hMask := pointIndicatorComplexity_le (m := m) (b := b) (w := w) hm hCover D
  have hProbe : complexity interpretation (single (probe t)) ≤ 4 * m + 1 := by
    have hEq : probe t = (fun z => t 0 ^^ (Fin.tail t ⬝ᵥ z)) := funext fun z => by
      simp only [probe, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      change (t 0 * true + ∑ i : Fin m, t i.succ * z i) = (t 0 ^^ (Fin.tail t ⬝ᵥ z))
      rw [Bool.mul_eq_and, Bool.and_true, Bool.add_eq_xor]
      rfl
    rw [hEq]
    exact complexity_affine_dot_le (Fin.tail t) (t 0)
  have hSum := complexity_xor_le (probe t) mask
  have hPow4 : 4 ≤ 2 ^ (w + 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ w + 2)
  have hSub : (b + 1) * (2 ^ (w + 2) - 4) + 4 * (b + 1) = (b + 1) * 2 ^ (w + 2) := by
    rw [mul_comm 4 (b + 1), ← Nat.mul_add, Nat.sub_add_cancel hPow4]
  have hD : (b + 1) * D.card ≤ (b + 1) * budget := Nat.mul_le_mul_left _ h
  have hBound : 5 * m + (b + 1) * (2 ^ (w + 2) - 4) + (b + 1) * budget + 6 ≤ m ^ 2 := by
    nlinarith [hBudget, hSub]
  exact hSum.trans (by
    change complexity interpretation (single (probe t)) +
      complexity interpretation (single mask) + 4 ≤ m ^ 2
    have hMask' : complexity interpretation (single mask) ≤
        m + (b + 1) * (2 ^ (w + 2) - 4) + (b + 1) * D.card + 1 := hMask
    omega)

private theorem isThreeWise_probeTable (m : ℕ) :
    Cslib.Probability.IsKWiseIndependentHash 3 (probeTable (m := m)) :=
  (Cslib.BitString.LinearHash.isKWiseIndependentHash_dotProduct_cons_true m).comp
    (BitString.equivFin m).symm.injective

private def probesWithPair {m : ℕ} (i j : Fin (2 ^ m)) (a b : Bool) :
    Finset (BitString (m + 1)) :=
  Finset.univ.filter fun t => probeTable t i = a ∧ probeTable t j = b

private theorem probesWithPair_dens {m : ℕ} (i j : Fin (2 ^ m)) (hij : i ≠ j) (a b : Bool) :
    (probesWithPair i j a b).dens = ((2 : ℚ≥0) ^ 2)⁻¹ := by
  let T : Finset (Fin (2 ^ m)) := {i, j}
  let y : T → Bool := fun x => if x.val = i then a else b
  have hCard2 : T.card = 2 := Finset.card_pair hij
  have hEq : Finset.univ.filter (fun t : BitString (m + 1) => T.restrict (probeTable t) = y) =
      probesWithPair i j a b := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, probesWithPair,
      Finset.restrict, funext_iff, Subtype.forall, T, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => ⟨by simpa [y] using h i (Or.inl rfl),
      by simpa [y, hij.symm] using h j (Or.inr rfl)⟩, fun ⟨hi, hj⟩ x hx => ?_⟩
    rcases hx with rfl | rfl <;> simp [y, hi, hj, hij.symm]
  have hDens := (isThreeWise_probeTable m).dens_filter_restrict_eq (by omega : T.card ≤ 3) y
  rw [hEq, hCard2, Fintype.card_bool] at hDens
  exact hDens

private theorem probesWithPair_nonempty {m : ℕ} (i j : Fin (2 ^ m)) (hij : i ≠ j) (a b : Bool) :
    (probesWithPair i j a b).Nonempty := by
  rw [← Finset.dens_ne_zero, probesWithPair_dens i j hij a b]
  simp

private theorem twice_card_mismatch {m : ℕ} (i j k : Fin (2 ^ m)) (a b c : Bool)
    (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) :
    2 * ((probesWithPair i j a b).filter fun t => probeTable t k ≠ c).card =
      (probesWithPair i j a b).card := by
  let T' : Finset (Fin (2 ^ m)) := {k, i, j}
  let y' : T' → Bool := fun x => if x.val = k then !c else if x.val = i then a else b
  have hCard3 : T'.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hik.symm, hjk.symm]), Finset.card_pair hij]
  have hEq3 : Finset.univ.filter (fun t : BitString (m + 1) => T'.restrict (probeTable t) = y') =
      (probesWithPair i j a b).filter fun t => probeTable t k ≠ c := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, probesWithPair,
      Finset.restrict, funext_iff, Subtype.forall, T', Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h => ⟨⟨by simpa [y', hik] using h i (Or.inr (Or.inl rfl)),
        by simpa [y', hjk, hij.symm] using h j (Or.inr (Or.inr rfl))⟩,
        by have hk := h k (Or.inl rfl); simp [y'] at hk; simp [hk]⟩,
      fun ⟨⟨hi, hj⟩, hk⟩ x hx => ?_⟩
    rcases hx with rfl | rfl | rfl
    · simp [y', Bool.eq_not_of_ne hk]
    · simp [y', hik, hi]
    · simp [y', hjk, hij.symm, hj]
  have h2 := probesWithPair_dens i j hij a b
  have h3 := (isThreeWise_probeTable m).dens_filter_restrict_eq (by omega : T'.card ≤ 3) y'
  rw [hEq3, hCard3, Fintype.card_bool] at h3
  simp only [Finset.dens, BitString.card, Nat.cast_pow, Nat.cast_ofNat] at h2 h3
  have hPos : (0 : ℚ≥0) < (2 : ℚ≥0) ^ (m + 1) := by positivity
  have hRat :
      (2 : ℚ≥0) * (((probesWithPair i j a b).filter fun t => probeTable t k ≠ c).card : ℚ≥0) =
        ((probesWithPair i j a b).card : ℚ≥0) := by
    have hMul := congrArg (· * ((2 : ℚ≥0) ^ (m + 1))) h3
    have hMul2 := congrArg (· * ((2 : ℚ≥0) ^ (m + 1))) h2
    rw [div_mul_cancel₀ _ hPos.ne'] at hMul hMul2
    calc (2 : ℚ≥0) * _ = 2 * (((2 : ℚ≥0) ^ 3)⁻¹ * (2 : ℚ≥0) ^ (m + 1)) := by rw [hMul]
      _ = ((2 : ℚ≥0) ^ 2)⁻¹ * (2 : ℚ≥0) ^ (m + 1) := by norm_num; ring
      _ = _ := hMul2.symm
  exact_mod_cast hRat

private theorem exists_probeTable_mismatch_le {m budget : ℕ}
    (P : Finset (Fin (2 ^ m))) (x : BitString (2 ^ m)) (hP : P.card ≤ 2 * budget + 1)
    (i j : Fin (2 ^ m)) (hi : i ∉ P) (hj : j ∉ P) (hij : i ≠ j) (a b : Bool) :
    ∃ t : BitString (m + 1), probeTable t i = a ∧ probeTable t j = b ∧
      (P.filter fun k => probeTable t k ≠ x k).card ≤ budget := by
  let S := probesWithPair i j a b
  let err (t : BitString (m + 1)) := (P.filter fun k => probeTable t k ≠ x k).card
  have hpos : 0 < S.card := (probesWithPair_nonempty i j hij a b).card_pos
  have hsum : 2 * (∑ t ∈ S, err t) = P.card * S.card := by
    calc
      2 * (∑ t ∈ S, err t) =
          ∑ k ∈ P, 2 * (S.filter fun t => probeTable t k ≠ x k).card := by
        simp_rw [err, Finset.card_filter, Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ _ ∈ P, S.card := Finset.sum_congr rfl fun k hk =>
        twice_card_mismatch i j k a b (x k) (fun h => hi (h ▸ hk)) (fun h => hj (h ▸ hk)) hij
      _ = P.card * S.card := by simp
  obtain ⟨t, ht, hlt⟩ := Finset.exists_lt_of_sum_lt_card_mul (s := S) (f := err)
    (c := budget + 1) <| Nat.lt_of_mul_lt_mul_left (a := 2) <| by
      rw [Nat.cast_id, hsum, show 2 * (S.card * (budget + 1)) = 2 * (budget + 1) * S.card by ac_rfl]
      exact Nat.mul_lt_mul_of_pos_right (by omega : P.card < 2 * (budget + 1)) hpos
  have herr : err t ≤ budget := by omega
  obtain ⟨hti, htj⟩ := (Finset.mem_filter.mp ht).2
  exact ⟨t, hti, htj, herr⟩

/-- Parametric pin-and-pair YES completion for `mcspSquare m` under a subtraction-free
shared-address gate budget. -/
theorem exists_yes_agree_on_pins_and_pair {m b w budget : ℕ}
    (hm : 0 < m) (hCover : m ≤ (b + 1) * (w + 1))
    (hBudget : 5 * m + (b + 1) * 2 ^ (w + 2) + (b + 1) * budget + 6 ≤ m ^ 2 + 4 * (b + 1))
    (P : Finset (Fin (2 ^ m))) (x : BitString (2 ^ m)) (hP : P.card ≤ 2 * budget + 1)
    (i j : Fin (2 ^ m)) (hi : i ∉ P) (hj : j ∉ P) (hij : i ≠ j) (a bVal : Bool) :
    ∃ T : BitString (2 ^ m), mcspSquare m T = true ∧
      (∀ k ∈ P, T k = x k) ∧ T i = a ∧ T j = bVal := by
  obtain ⟨t, hti, htj, herr⟩ := exists_probeTable_mismatch_le P x hP i j hi hj hij a bVal
  refine ⟨repair P x t, repair_accepted hm hCover hBudget P x t herr, ?_, ?_, ?_⟩
  · intro k hk
    exact Finset.piecewise_eq_of_mem _ _ _ hk
  · rw [repair, Finset.piecewise_eq_of_notMem _ _ _ hi, hti]
  · rw [repair, Finset.piecewise_eq_of_notMem _ _ _ hj, htj]

/-- After at most 159 arbitrary pins, each setting of a distinct pair of free entries has a
YES completion at the exact 1024-gate De Morgan cutoff. -/
theorem exists_yes_agree_on_pins_and_pair_32 (P : Finset (Fin (2 ^ 32))) (x : BitString (2 ^ 32))
    (hP : P.card ≤ 159) (i j : Fin (2 ^ 32)) (hi : i ∉ P) (hj : j ∉ P) (hij : i ≠ j)
    (a b : Bool) :
    ∃ T : BitString (2 ^ 32), mcspSquare 32 T = true ∧
      (∀ k ∈ P, T k = x k) ∧ T i = a ∧ T j = b :=
  exists_yes_agree_on_pins_and_pair (m := 32) (b := 7) (w := 3) (budget := 79)
    (by decide) (by decide) (by decide) P x hP i j hi hj hij a b

end Cslib.MCSP.AdaptiveWitnesses
